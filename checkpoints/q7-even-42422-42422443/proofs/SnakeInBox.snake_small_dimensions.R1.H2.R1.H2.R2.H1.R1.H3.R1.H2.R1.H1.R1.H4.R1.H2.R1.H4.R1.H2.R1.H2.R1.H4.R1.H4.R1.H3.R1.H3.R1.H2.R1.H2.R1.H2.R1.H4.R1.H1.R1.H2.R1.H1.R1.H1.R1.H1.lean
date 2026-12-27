import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34169 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1008908577555300398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8486529214475047567450) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 6789122477532624715798) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033271307) (lf 139646903238702) (lf 5033271307) (lf 5033271307)) (node (lf 11142328842871013457958) (lf 1035926877187440692) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1531287650886631492) (lf 1022424877887946778) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1024117) (lf 999913476820959258) (lf 1024117) (lf 1024117))) (node (node (lf 3556941843) (lf 1026922978682372154) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 16980353243) (lf 7674485122781442850828) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 103365099356196) (lf 3178761) (lf 3178761))) (node (node (lf 14832607387) (lf 1135026961187028997) (lf 14832607387) (lf 14832607387)) (node (lf 12819316918) (lf 1135024762163740748) (lf 12819316918) (lf 12819316918)) (node (lf 108203214782563297027211302) (lf 990895281644470286) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522881) (lf 127555966140476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 123151745400878) (lf 7046766629) (lf 7046766629)) (node (lf 12248998395249496195084) (lf 9371981940512506298464) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 999895884366217238) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187981) (lf 1008905279020367877) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 8486484157588052852788) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 15235022880) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 7674593220167616217120) (lf 7986667575) (lf 7986667575))) (node (node (lf 963853893275631750) (lf 119852807847941) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 1080966172667117626) (lf 3825655861) (lf 3825655861)) (node (lf 193520556769312) (lf 12751831052) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277077) (lf 108862791794726) (lf 3277077) (lf 3277077))) (node (node (lf 990895282853150860) (lf 1144037459715145824) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97322144410151951708749891) (lf 1135033558256894028) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282160193960348811304) (lf 14765113358) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3539279) (lf 990906280384790596) (lf 3539279) (lf 3539279)))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 1080987063388209198) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412305) (lf 1022413881831981068) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856689) (lf 999907978994302998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 8043618185729653817398) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348761) (lf 16845766704) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056411) (lf 990895282852429856) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 139647037456460) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 8486484160886587736122) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 7674521152677973508110) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 114361021104176) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 1144040758115811430) (lf 15100813457) (lf 15100813457)) (node (lf 125357748953220) (lf 1035951066443415630) (lf 125357748953220) (lf 125357748953220)) (node (lf 8855486620552901755048) (lf 7231862348601457147924) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359067) (lf 14899789894) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646727) (lf 9060335662) (lf 1646727) (lf 1646727)) (node (lf 12685025421) (lf 8486322028001467220020) (lf 12685025421) (lf 12685025421)) (node (lf 131956429430928) (lf 1022431474152505358) (lf 131956429430928) (lf 131956429430928)) (node (lf 811091) (lf 7674566195271317061658) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252850316) (lf 1144014369836744758) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 1026920777310126134) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350227) (lf 15235334214) (lf 122610379350227) (lf 122610379350227)) (node (lf 210015244730486) (lf 990906277968871456) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12550627475) (lf 139647037456462) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 9298239979323086733370) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 7674566188674247294990) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506487) (lf 118759604551736) (lf 3506487) (lf 3506487))) (node (node (lf 10773132748219717271556) (lf 98961281417262) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 9371927891819419615318) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 12751896596) (lf 1941675) (lf 1941675)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 819747502366670982) (lf 1135009369000722478) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262142083443769540) (lf 8855473103149164445786) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484325) (lf 7674566193072293806102) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 981883680853704756) (lf 1450033) (lf 1450033)) (node (lf 1531287650483863572) (lf 1022407286104293408) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 958517) (lf 14765211674) (lf 958517) (lf 958517))) (node (node (lf 12147957909) (lf 1080966174210916410) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091735) (lf 9371972910223507357750) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 82472767504396) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449))) (node (node (lf 12684894349) (lf 1144034160575987719) (lf 12684894349) (lf 12684894349)) (node (lf 17047216310) (lf 1035947767908483148) (lf 17047216310) (lf 17047216310)) (node (lf 1071984270166999206) (lf 122058542530574) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293511) (lf 13289111622) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 981902372551442478) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 9298194966416557129828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 101165136543766) (lf 17114718439) (lf 17114718439))) (node (node (lf 5301985295) (lf 1026919677798285319) (lf 5301985295) (lf 5301985295)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 1022424878559035428) (lf 122609976631495) (lf 122609976631495)) (node (lf 15638143161) (lf 6789194540624220913696) (lf 15638143161) (lf 15638143161))) (node (node (lf 1253401) (lf 125351037075461) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 1008908577555464250) (lf 3825639449) (lf 3825639449)) (node (lf 123710025212121) (lf 114358605185036) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 6936804530807277813808) (lf 3277079) (lf 3277079))) (node (node (lf 1812127759) (lf 1135032458745249797) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 1144052852273938508) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 5903633724897170210836) (lf 16175145191) (lf 16175145191)) (node (lf 3375445) (lf 8560262135479863541828) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 100064618266629) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 1135032458745249838) (lf 1400971) (lf 1400971)) (node (lf 62128917192781) (lf 124809334849548) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 114359276273686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436088337) (lf 981884780365135877) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 9297996782744185028662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 124807321976892) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 936853186835775520) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780629) (lf 119852807864327) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 8412724206189379584058) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 6493947546356924235790) (lf 827491) (lf 827491)) (node (lf 3408175) (lf 127555160834096) (lf 3408175) (lf 3408175))) (node (node (lf 2885984291) (lf 1135039056553410672) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 1080989262411497550) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 6936768486617095995412) (lf 892971) (lf 892971)) (node (lf 3490139) (lf 122060556337232) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646725) (lf 119855827861550) (lf 1646725) (lf 1646725)) (node (lf 15906152589) (lf 837768491972378676) (lf 15906152589) (lf 15906152589)) (node (lf 712787) (lf 16845488142) (lf 712787) (lf 712787)) (node (lf 2056437) (lf 91269800181786) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 102259816349701) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 8412679167994082541622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439131) (lf 1044959922079203408) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204511707358) (lf 118757993938976) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 14698373275) (lf 1035945571099918422) (lf 14698373275) (lf 14698373275)) (node (lf 8389107765) (lf 119852807864396) (lf 8389107765) (lf 8389107765)) (node (lf 134705812644005) (lf 90169483231246) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309881) (lf 122058542907452) (lf 3309881) (lf 3309881))) (node (node (lf 12148056227) (lf 1026919677798285358) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 8855464093750886432854) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 122060555845652) (lf 1859787) (lf 1859787)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 119852807847982) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107553867) (lf 9372026973210245202010) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 87970996813846) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 98965106835508) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 1135006070466002996) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 1022420480244023328) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 6125057710773940551712) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 1144016568389681157) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 9372026953419035902006) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621479638) (lf 999887087601975308) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))) (node (node (lf 14832279693) (lf 1035951066443415557) (lf 14832279693) (lf 14832279693)) (node (lf 4094042145) (lf 1026943867054456908) (lf 4094042145) (lf 4094042145)) (node (lf 62129454243941) (lf 107761669537806) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440973) (lf 1802430) (lf 3440973) (lf 3440973)))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 1008926169741606958) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758518798) (lf 9372081021903331885156) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129454063665) (lf 936853186164686870) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174434898054) (lf 1080962875541815348) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388627) (lf 9298185932829023305780) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962176198) (lf 1022425978204897318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 134155989614776) (lf 96767761055776) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5972893719) (lf 126452897726540) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 1144016568389845050) (lf 12416639157) (lf 12416639157)) (node (lf 123710025179297) (lf 855765302590472206) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359007) (lf 101166881374256) (lf 3359007) (lf 3359007))) (node (node (lf 157231907782670) (lf 1144039658134208519) (lf 157231907782670) (lf 157231907782670)) (node (lf 1613893) (lf 1135024762163740750) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 84672327663636) (lf 15638257833) (lf 15638257833)) (node (lf 3490133) (lf 14899773508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204817) (lf 98964972404782) (lf 204817) (lf 204817)) (node (lf 12685025451) (lf 1135039055815114798) (lf 12685025451) (lf 12685025451)) (node (lf 101553310987325458780586000) (lf 675618016075104270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085497268139327664) (lf 14765178902) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456911) (lf 1035927978913873974) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 981884780365316150) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 16845865020) (lf 15101272217) (lf 15101272217)) (node (lf 1139548161054703836) (lf 7305793446681575456800) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563942553) (lf 125353386082382) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 9371954898024021098554) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 7305604285601620901902) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 103366441533496) (lf 3522863) (lf 3522863))) (node (node (lf 12013838499) (lf 1144046255808168048) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 1135033558256894030) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 990893083023835156) (lf 909355) (lf 909355)) (node (lf 3408225) (lf 122060556402776) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384601) (lf 125353386082350) (lf 1384601) (lf 1384601)) (node (lf 1062946280492531852) (lf 8855274923874838855732) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14698602707) (lf 1022431474555158548) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 990893083426488346) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 963872583899070522) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 15235481688) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 14899478560) (lf 3162371) (lf 3162371))) (node (node (lf 10805797005) (lf 1144031962157006934) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021045) (lf 131948912164940) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 91268994875406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 107764756545596) (lf 3473723) (lf 3473723))) (node (node (lf 15369314469) (lf 981884780365135918) (lf 15369314469) (lf 15369314469)) (node (lf 7047094345) (lf 9298239994716249522262) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 6493947550754970746902) (lf 1663147) (lf 1663147)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 138546787221550) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 9298185957018279116896) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 999890386807996438) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206973497100812292) (lf 981883680853491717) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131953274978448) (lf 9298122882434240004148) (lf 131953274978448) (lf 131953274978448)) (node (lf 12618104419557713788950) (lf 1022435873407041568) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 90170691190816) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 9060335692) (lf 118207768879251) (lf 118207768879251)) (node (lf 828762948696850582) (lf 981886979388571706) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843297) (lf 990888684440387596) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 101166210285606) (lf 3293455) (lf 3293455))) (node (node (lf 990879889287708812) (lf 1135030259721961477) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 175925887434784) (lf 1080989262411497548) (lf 175925887434784) (lf 175925887434784)) (node (lf 62129454227529) (lf 999913476015652878) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408207) (lf 999907982081310788) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 1135026961187029038) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 9372081028500401651824) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 7674728322658879438870) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 1135006071204577332) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1022420481317765168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007707) (lf 990893083829141536) (lf 1007707) (lf 1007707))) (node (node (lf 3825475609) (lf 138547391594572) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 9298122885732774887482) (lf 12416622745) (lf 12416622745)) (node (lf 123709890896033) (lf 6936651389728249266190) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 12752126000) (lf 3522847) (lf 3522847))) (node (node (lf 794657) (lf 1080990363466727526) (lf 794657) (lf 794657)) (node (lf 125907571876035) (lf 1080983764853276750) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638241481) (lf 7969714097152671875092) (lf 15638241481) (lf 15638241481)) (node (lf 3473751) (lf 990910678565584966) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1106053) (lf 102263641554990) (lf 1106053) (lf 1106053)) (node (lf 12684976269) (lf 819754093462863924) (lf 12684976269) (lf 12684976269)) (node (lf 132506252353681) (lf 1022408384407977998) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 6493974574551758274586) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 1080963975187660854) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 1135007169977614390) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547387064346) (lf 1022431477776384068) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 9335178535360133824700) (lf 7674737335355692335136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959644179) (lf 131950455947342) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 9371972912422530613306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 990899682509619256) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 1144052852877934716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 8412697199984778100822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 103364025614356) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3514795) (lf 15571058792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 131950455947310) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 963869282075770932) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 122058542628890) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1008908580038639674) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 9371927874227233570870) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224362949183415074970) (lf 1859806) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 6789194542823244169252) (lf 3449251) (lf 3449251))) (node (node (lf 12684845205) (lf 1026940570868416602) (lf 12684845205) (lf 12684845205)) (node (lf 16980091061) (lf 1008923970718318668) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 96766553096206) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 999917877149237308) (lf 3350935) (lf 3350935))) (node (node (lf 56628003282983) (lf 102259682132014) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270279) (lf 8486511200076538052698) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 7674539171474529533974) (lf 8389533805) (lf 8389533805)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3506539) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1026922976333217838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 8855464095949909688410) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 6936696430122569564182) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885804043) (lf 139647037456430) (lf 2885804043) (lf 2885804043)) (node (lf 11142328842871013457934) (lf 1080962874132234292) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1531272257321074708) (lf 1022431474957811738) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8389566517) (lf 114359544709146) (lf 8389566517) (lf 8389566517))) (node (node (lf 3556974613) (lf 1035930177802911802) (lf 3556974613) (lf 3556974613)) (node (lf 101717107957927) (lf 8486529194683838267446) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 78074720927756) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 120959031083044) (lf 3211529) (lf 3211529))) (node (node (lf 10805747853) (lf 1135026961187028999) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044470) (lf 1144031961552699468) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407277777063) (lf 999902480899211278) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 891820491110137924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 126450682937390) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 9298240000213807661152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 96767089967126) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1008905281503756340) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 8855419039062914973748) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443580633) (lf 999890387479085088) (lf 16443580633) (lf 16443580633))) (node (node (lf 7896026202252887867526) (lf 119855827861580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 1135009369000869946) (lf 3825655849) (lf 3825655849)) (node (lf 193520556703776) (lf 990899679556829196) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293461) (lf 114360350015526) (lf 3293461) (lf 3293461))) (node (node (lf 2214813719) (lf 1035953265466703877) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 1144040757645852748) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960214593576) (lf 1044957168870948878) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211601) (lf 999913479639531588) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 1135030259721961518) (lf 3959775267) (lf 3959775267)) (node (lf 62127843434513) (lf 1022424876948422668) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 108861718052886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 837769595174993974) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 8264979114614571089974) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288969) (lf 1022420481854636088) (lf 6510288969) (lf 6510288969)) (node (lf 2056379) (lf 999902482107170848) (lf 2056379) (lf 2056379))) (node (node (lf 10805780631) (lf 117653516173317) (lf 10805780631) (lf 10805780631)) (node (lf 11585104750433446281258) (lf 8855419042361449857082) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1013431976714698912) (lf 990874390923231246) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162407) (lf 118759067680816) (lf 3162407) (lf 3162407))) (node (node (lf 123156108083344) (lf 1144040758250029158) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 1080987063388209230) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 90169885884436) (lf 909421) (lf 909421)) (node (lf 3391835) (lf 127556637229126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187973) (lf 117656804573230) (lf 1187973) (lf 1187973)) (node (lf 15906349233) (lf 8855256909476329340980) (lf 15906349233) (lf 15906349233)) (node (lf 1080987069898621072) (lf 124809334865934) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 990879889286758426) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 102259682131973) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1080963973643878454) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 1022435876628267088) (lf 122610379350219) (lf 122610379350219)) (node (lf 210015244730478) (lf 999913477223612448) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 14698111123) (lf 981902375571374166) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 9372026955618059157562) (lf 4094124085) (lf 4094124085)) (node (lf 107598382910851810972958756) (lf 990879888481452046) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522871) (lf 14765457464) (lf 3522871) (lf 3522871))) (node (node (lf 10773348921001831055364) (lf 963869282075574318) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 8855446079352376918102) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 990899680093700116) (lf 1958115) (lf 1958115)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 1035920284480454790) (lf 1144016568389681198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 9298194960918998990938) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 7969714098252183502870) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 98964972601396) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 1008905279020580916) (lf 3288719401) (lf 3288719401)) (node (lf 1531287650886516756) (lf 1022408385615937568) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2072821) (lf 1044957169676255258) (lf 2072821) (lf 2072821))) (node (node (lf 810731505810817156) (lf 1135009369000722437) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 8855473083357955145782) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862871) (lf 6493974566855176880140) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 14899511332) (lf 3326217) (lf 3326217))) (node (node (lf 14832377997) (lf 1144034161180262490) (lf 14832377997) (lf 14832377997)) (node (lf 139650796044470) (lf 1080983764853276748) (lf 139650796044470) (lf 139650796044470)) (node (lf 1044962122311188646) (lf 12751847438) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342663) (lf 13960200272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1008923970718318638) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 9371981942711529554020) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084813030) (lf 990895282181341206) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 81605370723237347941498886) (lf 1035926877187244037) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 9298167918430513791028) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 124809335046180) (lf 122609976631447) (lf 122609976631447)) (node (lf 16376463576) (lf 7674638256163890004000) (lf 16376463576) (lf 16376463576))) (node (node (lf 1677910037) (lf 125353251864652) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1035930175722340410) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025212113) (lf 14765096972) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 855785096081768496) (lf 3326231) (lf 3326231))) (node (node (lf 157232310468630) (lf 1135032459349426276) (lf 157232310468630) (lf 157232310468630)) (node (lf 14161600707) (lf 981902372551442510) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 6789077440436839301140) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 118760409858116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 9060319237) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 1144039658134208558) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395921) (lf 124809469067276) (lf 53331750395921) (lf 53331750395921)) (node (lf 8892402629997261095088) (lf 118757322850326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 9371783759039157452854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384969) (lf 124809335242812) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756220) (lf 120959031050272) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416393365) (lf 119855827861582) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 8486511182484352008250) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843875) (lf 6936669404126758780942) (lf 843875) (lf 843875)) (node (lf 3440943) (lf 855787295641927736) (lf 3440943) (lf 3440943))) (node (node (lf 2886000675) (lf 1144046255204073477) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1135032458745249870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 96766955749396) (lf 909411) (lf 909411)) (node (lf 3539291) (lf 14765654096) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253521) (lf 123154228576302) (lf 1253521) (lf 1253521)) (node (lf 15906349197) (lf 8043618184630142189620) (lf 15906349197) (lf 15906349197)) (node (lf 745555) (lf 1022407285298987028) (lf 745555) (lf 745555)) (node (lf 2007267) (lf 990888685379911706) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 102263507501114) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 8855401025763917086774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733373595) (lf 15235416144) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204511707326) (lf 122060555943968) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 120409073868939) (lf 1080981567373705302) (lf 120409073868939) (lf 120409073868939)) (node (lf 1423205656064114740) (lf 123151745400908) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 128108474179749) (lf 7305658328797149446158) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 12752224316) (lf 3359035) (lf 3359035))) (node (node (lf 15369281699) (lf 1080962874132037678) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 9371972927815693402198) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 14765162516) (lf 1859755) (lf 1859755)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 123151745384494) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 9372081016405773746266) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 855775198732140566) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 963869282075574277) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1144013269854961716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426915254295) (lf 1022424878290599968) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 6493992592248802672672) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659603) (lf 1144016568860000314) (lf 5838659603) (lf 5838659603)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010940122) (lf 87970325725196) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260685) (lf 96768163708966) (lf 3260685) (lf 3260685))) (node (node (lf 14832607381) (lf 1035951068658057312) (lf 14832607381) (lf 14832607381)) (node (lf 3825606689) (lf 1080987063388209228) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498697) (lf 999907978457432078) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457357) (lf 1818814) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 1026940568519524398) (lf 12416524453) (lf 12416524453)) (node (lf 12322920480632667160590) (lf 9298240003512342544486) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992464) (lf 120959030968342) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9664848006) (lf 1080962875676033076) (lf 9664848006) (lf 9664848006)) (node (lf 12550824099) (lf 9371972909123995729972) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962176150) (lf 1044959919260631078) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 15571026104) (lf 855785095008026656) (lf 15571026104) (lf 15571026104))) (node (node (lf 2214797333) (lf 131948912148485) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 8043744288718243676218) (lf 12416639145) (lf 12416639145)) (node (lf 123710025113761) (lf 81373390077966) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408159) (lf 7674692308155511570480) (lf 3408159) (lf 3408159))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 5167947843) (lf 1008926169741606990) (lf 5167947843) (lf 5167947843)) (node (lf 16175145189) (lf 6493974571253223391252) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 127556503011396) (lf 3359063) (lf 3359063)))) (node (node (node (lf 335889) (lf 100064618266670) (lf 335889) (lf 335889)) (node (lf 11879669901) (lf 1144046255204073518) (lf 11879669901) (lf 11879669901)) (node (lf 101553901283135817486237712) (lf 1022399588314824718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 1044957169407819798) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 1080963973643681797) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1008906378532192310) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 114361960783952) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 7674728328156437577760) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14564139161) (lf 126450682937349) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 8486529196882861523002) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 7674539167076483022862) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 936853188446388280) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 1144052852273938437) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1135039055815114830) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 101165002326036) (lf 811083) (lf 811083)) (node (lf 3440993) (lf 14765719640) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646745) (lf 126452763508782) (lf 1646745) (lf 1646745)) (node (lf 1062952877965000844) (lf 9297996781644673400884) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134467) (lf 124809334915092) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 101165404979226) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 981886979388424197) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 8486484158687564480566) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 127558584336488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 127554087092256) (lf 3195139) (lf 3195139))) (node (node (lf 12684894363) (lf 1008926169741606917) (lf 12684894363) (lf 12684894363)) (node (lf 1548475) (lf 138546787237964) (lf 1548475) (lf 1548475)) (node (lf 8707908163813707907236) (lf 7305703364793423233038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506491) (lf 108864268189756) (lf 3506491) (lf 3506491))) (node (node (lf 15369412773) (lf 1026920777309929518) (lf 15369412773) (lf 15369412773)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 6936669408524805292054) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 139646433067054) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162629) (lf 9371972933313251541088) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 91269531746326) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797105876965343236) (lf 981883683739484212) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 9371909858729212428340) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 124809335013408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800631) (lf 6494001599448057430048) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 117653516156933) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552431766) (lf 1008908577555447866) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287299617) (lf 96766418878476) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 103365233573926) (lf 3178773) (lf 3178773))) (node (node (lf 990895282853200020) (lf 1135030259721961479) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175925887369248) (lf 1135032458745249868) (lf 175925887369248) (lf 175925887369248)) (node (lf 62129454227497) (lf 114358739402766) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440975) (lf 8560181070686570725444) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 1144034160575987758) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 1022395190134030348) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 990899680227917846) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 1144013269854748677) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 9372026952319524274228) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 124809335144496) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 999900283083882528) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 138547525812300) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 9371909862027747311674) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622460577) (lf 855766402102116366) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 107763951239216) (lf 3178789) (lf 3178789))) (node (node (lf 6509830169) (lf 1135033558256893957) (lf 6509830169) (lf 6509830169)) (node (lf 109964384813188) (lf 1135026961187029070) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241449) (lf 990879888884105236) (lf 15638241449) (lf 15638241449)) (node (lf 3490135) (lf 118760544075846) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1187975) (lf 8926101550) (lf 1187975) (lf 1187975)) (node (lf 12685025445) (lf 7896026217641687826484) (lf 12685025445) (lf 12685025445)) (node (lf 131956429430984) (lf 1022413881966198798) (lf 131956429430984) (lf 131956429430984)) (node (lf 974947) (lf 6936696432321592819738) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1135007169977434117) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1144014369366573110) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547386998810) (lf 124809335308356) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2089087) (lf 990900780410650656) (lf 2089087) (lf 2089087))) (node (node (lf 3959644171) (lf 138546787237893) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 8855473085556978401338) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930430971941) (lf 6936696425724523053070) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 107764488110136) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 819754091852234798) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 8486484176279750525014) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958125) (lf 891817189756682260) (lf 1958125) (lf 1958125)) (node (lf 3375461) (lf 15571075176) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1006739467) (lf 138546786975749) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 981883680853688372) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 124809334931478) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1126034062429536434) (lf 12751945754) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161240211) (lf 1008908577555300359) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 8412724203990356328502) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956382669815962) (lf 2056414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 6936768495413189017636) (lf 3514795) (lf 3514795))) (node (node (lf 14832328853) (lf 1035947767908483077) (lf 14832328853) (lf 14832328853)) (node (lf 16980091061) (lf 1026938369496236108) (lf 16980091061) (lf 16980091061)) (node (lf 65427854647335) (lf 990893082621181966) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 118759872987196) (lf 3375425) (lf 3375425))) (node (node (lf 56628540153895) (lf 102259816349742) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012103) (lf 8855446081551400173658) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 990876590483390486) (lf 7584194637) (lf 7584194637)) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 1035930175722176558) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 9298185953719744233562) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 855771900197208086) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 819754097153851444) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842871013425166) (lf 1135006070465986612) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1531287650886631444) (lf 124809334964250) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 958565) (lf 118757591285786) (lf 958565) (lf 958565))) (node (node (lf 10182836929063844724740) (lf 1080966172666970117) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 8855464076158700388406) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553499295962) (lf 7231790286609372577804) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227913) (lf 122058542710820) (lf 3227913) (lf 3227913))) (node (node (lf 12684894357) (lf 1135026961925505114) (lf 12684894357) (lf 12684894357)) (node (lf 139650796044470) (lf 1008926169741606988) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608413863) (lf 103363622961166) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457347) (lf 122058945577028) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 131948912164910) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386380) (lf 9372026976508780085344) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194343) (lf 990893083158052886) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 1008905281637974068) (lf 5301739535) (lf 5301739535)) (node (lf 12282405043) (lf 9298140896832749518900) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443580601) (lf 8560036935707285307424) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870386017198214) (lf 123151745384453) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655833) (lf 1144016568389828666) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401054597152) (lf 107761535320076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 14765309990) (lf 3162391) (lf 3162391))) (node (node (lf 2214813711) (lf 1035953267547095140) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 1135039055815114828) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 14899331086) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 8560226106682844512324) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 9060073477) (lf 319495) (lf 319495)) (node (lf 1400995) (lf 1144037459110920238) (lf 1400995) (lf 1400995)) (node (lf 53331750395977) (lf 1022431474018287628) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 990906277297782806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 100064618463286) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 8412553067204515938358) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 124809335210040) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 103364830920736) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 117656804573262) (lf 12416393367) (lf 12416393367)) (node (lf 11585104750433446281242) (lf 9298140900131284402234) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1013431976446263456) (lf 999881590177972238) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 14765391920) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1135039055815114757) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1135030259721961550) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 855775198597922836) (lf 893027) (lf 893027)) (node (lf 3440987) (lf 8560262142076933308496) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1253509) (lf 119852807602181) (lf 1253509) (lf 1253509)) (node (lf 15906250893) (lf 9297978767246163886132) (lf 15906250893) (lf 15906250893)) (node (lf 1080987069898621072) (lf 1044959917650018318) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 679987) (lf 999887088541499418) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 102263507484730) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1135007169977630774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350171) (lf 124809335406672) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884832141422) (lf 114359947362336) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12550627467) (lf 1026938371710943318) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 9372080998813587701818) (lf 8389107771) (lf 8389107771)) (node (lf 107598678058756990325784612) (lf 999887087736193038) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178809) (lf 14899675192) (lf 3178809) (lf 3178809))) (node (node (lf 10773348927598900822020) (lf 981883680853491758) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286983) (lf 9298167937122211463254) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 107762072190996) (lf 1958091) (lf 1958091)) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 5235114030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 9371981937213971415130) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 990879889018322966) (lf 2072813) (lf 2072813))) (node (node (lf 10403045515) (lf 98965106819124) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 1026919677798498356) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 1022413883174158368) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 14899429402) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 1135009369605242938) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 9298194941127789690934) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202699612375) (lf 7674566187574735667212) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 6789194543922755797030) (lf 3178765) (lf 3178765))) (node (node (lf 14832607393) (lf 1026943869269082208) (lf 14832607393) (lf 14832607393)) (node (lf 4094107697) (lf 1135026961187029068) (lf 4094107697) (lf 4094107697)) (node (lf 1071983720075411622) (lf 7674728318260832927758) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375437) (lf 122060287754328) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 1080981565829988398) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551622) (lf 9298240002412830916708) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1974385) (lf 999902481436082198) (lf 1974385) (lf 1974385))) (node (node (lf 79174434898054) (lf 1035926879268028468) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550856883) (lf 9371954894725486215220) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 1044959919126413348) (lf 118211661586583) (lf 118211661586583)) (node (lf 16376463544) (lf 990888685782564896) (lf 16376463544) (lf 16376463544))) (node (node (lf 2214797335) (lf 125353386082380) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974313) (lf 1080966172667134010) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025212065) (lf 14899314700) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408153) (lf 7674674293757002055728) (lf 3408153) (lf 3408153))) (node (node (lf 157232310468622) (lf 1135032459483644004) (lf 157232310468622) (lf 157232310468622)) (node (lf 14161633475) (lf 1008923970718318670) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 7969669061156398088212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424597) (lf 122060556238916) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 119855827861509) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 1080990361923141678) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 15234859020) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 122060555862038) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 1026920779524898870) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 100060793241654) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 1044959920737026108) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 122058542678048) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 123154362794062) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 8855446063959214129210) (lf 105016045559987) (lf 105016045559987)) (node (lf 811075) (lf 855768601125404686) (lf 811075) (lf 811075)) (node (lf 3457327) (lf 7674692312553558081592) (lf 3457327) (lf 3457327))) (node (node (lf 3422871587) (lf 1144046255673950320) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821732469624815622) (lf 1144039658134208590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007727) (lf 6936804515414115024916) (lf 1007727) (lf 1007727)) (node (lf 3318163) (lf 14899871824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384593) (lf 123154362794030) (lf 1384593) (lf 1384593)) (node (lf 846773498378748044) (lf 8264979113515059462196) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107619411) (lf 1022418280415428628) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 999895884634652698) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 102263641718842) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 9298122883533751631926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 120960775381080) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204511576254) (lf 1044956070567280672) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 981886983751221386) (lf 1135024762163740677) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 125351037091916) (lf 12685107381) (lf 12685107381)) (node (lf 134705543946405) (lf 990883187016384526) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391803) (lf 990899682778054716) (lf 3391803) (lf 3391803))) (node (node (lf 125906229436579) (lf 1135006070465789998) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 8855473100950141190230) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 14899380244) (lf 2056395) (lf 2056395)) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 126450682921006) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 8486529217773582450784) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 7305658333195195957270) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 963869285229969460) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 8043744285419708792884) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 1022425977802244128) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 7674584212968361459744) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 1144016568389681159) (lf 5838921751) (lf 5838921751)) (node (lf 855785096552530086) (lf 102259816497210) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 139653010940118) (lf 90169349013516) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326221) (lf 855785095410679846) (lf 3326221) (lf 3326221))) (node (node (lf 14832607373) (lf 1080987063388209159) (lf 14832607373) (lf 14832607373)) (node (lf 1441184869865881632) (lf 1135030259721961548) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731273498665) (lf 108861181181966) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490125) (lf 15570813032) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 1035947767908483118) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 9372026979807314968678) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 122058542596118) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597698182) (lf 1135006070465789957) (lf 9597698182) (lf 9597698182)) (node (lf 12550824083) (lf 8855473082258443518004) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 15235072038) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 7674674284960909033504) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 131950321729612) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 8486466146488078221370) (lf 12416639129) (lf 12416639129)) (node (lf 123709890961617) (lf 5903633721598635327502) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473695) (lf 103365904662576) (lf 3473695) (lf 3473695))) (node (node (lf 270361) (lf 1080990361923141637) (lf 270361) (lf 270361)) (node (lf 5167980613) (lf 1026940568519524430) (lf 5167980613) (lf 5167980613)) (node (lf 132506789388489) (lf 6789122476433113088020) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408215) (lf 999913479773749318) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598033) (lf 102258474074117) (lf 598033) (lf 598033)) (node (lf 12684976293) (lf 1144052852273938478) (lf 12684976293) (lf 12684976293)) (node (lf 101553901350691461298454544) (lf 1022405085873045518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 14899396630) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1080963975053443126) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 1026920777310109750) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1859774) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 990899680899006496) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7969822190145161576596) (lf 126452897726542) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 8855464078357723643962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 990876589946519566) (lf 1859779) (lf 1859779)) (node (lf 3260721) (lf 122058542874680) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 1144052852743716988) (lf 12013854883) (lf 12013854883)) (node (lf 963880284776317062) (lf 1144046255204073550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 990895282047123476) (lf 811051) (lf 811051)) (node (lf 3473761) (lf 14899937368) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646761) (lf 126452897726510) (lf 1646761) (lf 1646761)) (node (lf 1062952877562298508) (lf 9371783757939645825076) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14430134419) (lf 15234924564) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 103364428267546) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 981886982408585274) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8855419040162426601526) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1802339) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 855775199671664676) (lf 3293443) (lf 3293443))) (node (node (lf 14832378011) (lf 1008926172358901850) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 139646433083468) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 990888684574605326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 114361826410556) (lf 3522875) (lf 3522875))) (node (node (lf 8412526037914533249156) (lf 1080963973643681838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 9372081014206750490710) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 855768601662275606) (lf 1941613) (lf 1941613)) (lf 3260777)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 117653516173358) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 855780696290361366) (lf 7449927727) (lf 7449927727))) (node (node (lf 1207006482650996740) (lf 981883680853491719) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3691421747) (lf 8265123228703135580212) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 124809469231136) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 6789149504627947126816) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 117653516156935) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 1026922976333365306) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193520556769360) (lf 101164465455116) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195157) (lf 882809991709884454) (lf 3195157) (lf 3195157))) (node (node (lf 990895282853200012) (lf 1135030260460388448) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175925618933792) (lf 1144039658134208588) (lf 175925618933792) (lf 175925618933792)) (node (lf 108807456308923179341512744) (lf 118756785979406) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457359) (lf 108864805060676) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1026943867054456878) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 1022398488668962828) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507191877809) (lf 107762206408726) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 9372080995515052818484) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288983) (lf 122057602654256) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 101165807632416) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 139646433067013) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764496) (lf 7231799294908138962958) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 999907980739133488) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 1135033558256893959) (lf 6509830161) (lf 6509830161)) (node (lf 1026930679425286276) (lf 1144034160575987790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 999887088138846228) (lf 16175145161) (lf 16175145161)) (node (lf 3539287) (lf 122060556255302) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1253511) (lf 9060319278) (lf 1253511) (lf 1253511)) (node (lf 11879620749) (lf 8043600170231632674868) (lf 11879620749) (lf 11879620749)) (node (lf 123159329702032) (lf 104463134908430) (lf 123159329702032) (lf 123159329702032)) (node (lf 974931) (lf 855771900465643546) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1135007170581987382) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 981884780365332534) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 1044959921273897028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 999907979665391648) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6107389979) (lf 138547391594574) (lf 6107389979) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 9298194943326812946490) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 855771899660337166) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 114361557975096) (lf 3424567) (lf 3424567))) (node (node (lf 55528894275619) (lf 837768490630152238) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575395639430) (lf 8855419057754612645974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941731) (lf 936853186030469140) (lf 1941731) (lf 1941731)) (lf 3391845))) (node (node (node (lf 1812045835) (lf 138547391594542) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 1008905279020564532) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973254165) (lf 15234940950) (lf 5973254165) (lf 5973254165)) (node (lf 2007157) (lf 107762474844186) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 1008908580172857402) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968597014) (lf 8855446061760190873654) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103322218715) (lf 15571116136) (lf 139103322218715) (lf 139103322218715)) (node (lf 3547567) (lf 990888686051000356) (lf 3547567) (lf 3547567))) (node (node (lf 12684845197) (lf 1035947770123173978) (lf 12684845197) (lf 12684845197)) (node (lf 2072765) (lf 1035945568885194828) (lf 2072765) (lf 2072765)) (node (lf 108203214782563847118798918) (lf 999900281875922958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 14765490236) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 963872580610506798) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 9298167939321234718810) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 84672461881366) (lf 8389501029) (lf 8389501029)) (lf 3391851))))) (node (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 1080966172666970158) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143177) (lf 9371972930014716657754) (lf 15638143177) (lf 15638143177)) (node (lf 1974509) (lf 7231844335302459260950) (lf 1974509) (lf 1974509))) (node (node (lf 10403029131) (lf 837768490630152197) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842320922066958) (lf 1144013269854945332) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544308436063285182484) (lf 15234973722) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7852564533) (lf 122060555894810) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147925139) (lf 1080966174076698682) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 9298185933928534933558) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 81373255860236) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 12752027684) (lf 3260681) (lf 3260681))) (node (node (lf 14832378005) (lf 1144034160575987717) (lf 14832378005) (lf 14832378005)) (node (lf 17047216314) (lf 1026940568519524428) (lf 17047216314) (lf 17047216314)) (node (lf 1071984270166999238) (lf 120959030902798) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3162439) (lf 13154893892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 138546787237934) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 9372081019704308629600) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114734831) (lf 999900282412793878) (lf 17114734831) (lf 17114734831))) (node (node (lf 5301723147) (lf 1026919680013271092) (lf 5301723147) (lf 5301723147)) (node (lf 12550840499) (lf 9371927873127721943092) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1022420480512458788) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443449529) (lf 91270202834976) (lf 16443449529) (lf 16443449529))) (node (node (lf 963870385950048390) (lf 123154362794060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639465) (lf 981886979388588090) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401054597152) (lf 108861046964236) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 14899527718) (lf 3211543) (lf 3211543))) (node (node (lf 2214780943) (lf 1035953267681312868) (lf 2214780943) (lf 2214780943)) (node (lf 14161584323) (lf 1144046255204073548) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 127552879132686) (lf 15638257893) (lf 15638257893)) (node (lf 3260753) (lf 114362363281476) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 98965106622469) (lf 581639) (lf 581639)) (node (lf 1532075) (lf 1080989262411497518) (lf 1532075) (lf 1532075)) (node (lf 62127843418185) (lf 1022435872064864268) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 999913476552523798) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 8855274924974350483510) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 15235219512) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065756268) (lf 891817190561988640) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 119852807864325) (lf 14563877015) (lf 14563877015)) (node (lf 11585104750433446215706) (lf 9371927876426256826426) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1013430876934635680) (lf 82472901722126) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359023) (lf 14899609648) (lf 3359023) (lf 3359023))) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 47834057990211) (lf 1144037459110920270) (lf 47834057990211) (lf 47834057990211)) (node (lf 893003) (lf 6789194534027151147028) (lf 893003) (lf 893003)) (node (lf 3473755) (lf 118761215164496) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384581) (lf 119855693643822) (lf 1384581) (lf 1384581)) (node (lf 12684927117) (lf 837768491838160948) (lf 12684927117) (lf 12684927117)) (node (lf 1728595) (lf 15234875406) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 87971265249306) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 102263641702458) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 8043744286519220420662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439179) (lf 124809469624400) (lf 121510733439179) (lf 121510733439179)) (node (lf 140203773386943) (lf 990910676015448096) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698111115) (lf 1026938371845161046) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 117653516173388) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076771388835266596) (lf 87970459942926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 936853188714823740) (lf 3277113) (lf 3277113))) (node (node (lf 10773348927599102173188) (lf 1008905279020367918) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7047028807) (lf 8486529212276024311894) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 999913476418306068) (lf 1958059) (lf 1958059)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 117653516156974) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107537483) (lf 9298239996915272777818) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 999887088273063958) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 98964972617780) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 1080962874132250676) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587159) (lf 1022418281220735008) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007221) (lf 127553684439066) (lf 2007221) (lf 2007221))) (node (node (lf 3691192343) (lf 1135009369739460666) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 9298239977124063477814) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373654) (lf 990879888347234316) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195149) (lf 990888686185218086) (lf 3195149) (lf 3195149))) (node (node (lf 12684796045) (lf 1026943869403299936) (lf 12684796045) (lf 12684796045)) (node (lf 4094107681) (lf 1144034160575987788) (lf 4094107681) (lf 4094107681)) (node (lf 1908841) (lf 990899679691046926) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 14497071192) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 1135024762163740718) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551566) (lf 9372026978707803340900) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856913489) (lf 103364159832086) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79174434898054) (lf 1035926879402246196) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388643) (lf 8855464075059188760628) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 15235055652) (lf 122609976533143) (lf 122609976533143)) (node (lf 16376332472) (lf 999895885037305888) (lf 16376332472) (lf 16376332472))) (node (node (lf 3825410071) (lf 126450682920965) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 1135009369000886330) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025179345) (lf 127552744914956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 8560118009296671146032) (lf 3162395) (lf 3162395))) (node (node (lf 157232310435854) (lf 1144039658604183652) (lf 157232310435854) (lf 157232310435854)) (node (lf 8338874188302428700867) (lf 1080981565829988430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 82473304375316) (lf 15638257865) (lf 15638257865)) (node (lf 3473749) (lf 14765555780) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 138547525812229) (lf 1630343) (lf 1630343)) (node (lf 11879669925) (lf 1135033558256893998) (lf 11879669925) (lf 11879669925)) (node (lf 62128917192777) (lf 16845471756) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 1044956069896192022) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715087) (lf 1035927978779656246) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 963870381587398710) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272265) (lf 15235252284) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585663037500) (lf 12751994912) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12416458905) (lf 125353251864654) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 9298167921729048674362) (lf 105016045559979) (lf 105016045559979)) (node (lf 811043) (lf 7231817309306648477710) (lf 811043) (lf 811043)) (node (lf 3506479) (lf 990895284463042616) (lf 3506479) (lf 3506479))) (node (node (lf 11208532131) (lf 1144046255204073479) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 1080990361923141710) (lf 118210990497987) (lf 118210990497987)) (node (lf 909387) (lf 7969822183543728963604) (lf 909387) (lf 909387)) (node (lf 3375457) (lf 127557308317776) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646737) (lf 125353251864622) (lf 1646737) (lf 1646737)) (node (lf 1062952877965000868) (lf 8412553066105004310580) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107586579) (lf 1022420479438716948) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 963872580610506757) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 8265123229802647207990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066907) (lf 124809335472216) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555359906676926) (lf 14765260832) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805797013) (lf 1135024762902249558) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 126450682937420) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229124) (lf 999890386271125518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 999906882032795708) (lf 3440955) (lf 3440955))) (node (node (lf 12148088997) (lf 100060658843694) (lf 12148088997) (lf 12148088997)) (node (lf 5973352521) (lf 9298194958719975735382) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 127553281785876) (lf 2056363) (lf 2056363)) (lf 3539303)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 131948912148526) (lf 3288670247) (lf 3288670247)) (node (lf 119860392116362) (lf 8855464099248444571744) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584210991) (lf 990883187553255446) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 963869285364187188) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8855401024664405458996) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788998) (lf 1022431475360464928) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800679) (lf 8560027928508030550048) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1144016568994218042) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855785096552530070) (lf 963872580610654266) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 139652943790294) (lf 7674638245168773726220) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 846764701211852940) (lf 1080987064931844192) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175925887434800) (lf 1144037459110920268) (lf 175925887434800) (lf 175925887434800)) (node (lf 62129454243913) (lf 990906276760911886) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359055) (lf 990900782826569796) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 1080983764853276718) (lf 12416589993) (lf 12416589993)) (node (lf 44535523156041) (lf 9372081023002843512934) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510795824) (lf 12751912982) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 1135006071070359604) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 9298194940028278063156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917878962077846) (lf 1022418282294476848) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1040507) (lf 7969822190140798730272) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 138546787221509) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 8855401027962940342330) (lf 12416622761) (lf 12416622761)) (node (lf 123709890961569) (lf 6493929531958414721038) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490079) (lf 936853187909517360) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 1080990361923141639) (lf 270353) (lf 270353)) (node (lf 6778626117) (lf 1035947767908483150) (lf 6778626117) (lf 6778626117)) (node (lf 132506789388457) (lf 7674566191972782178324) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424599) (lf 114362497499206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337262) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11476967565) (lf 819754093328646196) (lf 11476967565) (lf 11476967565)) (node (lf 132506252353737) (lf 1022407284896333838) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 127553416003606) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1080963973643681799) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 1080963973643862070) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547387064394) (lf 2056382) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1139548160517701820) (lf 107762877497376) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269787) (lf 131950321729614) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9298185936127558189114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 84671925010446) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 12752191544) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1144052852273938439) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1144052852273938510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 999902481301864468) (lf 614443) (lf 614443)) (node (lf 3490145) (lf 1818844) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7379454317793767374980) (lf 131950321729582) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062952877964951692) (lf 98961281613876) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698569923) (lf 1022405086409916438) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 936853186433122330) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1008908577555300357) (lf 14161207443) (lf 14161207443)) (node (lf 11437233557518980268054) (lf 9298140897932261146678) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9224371956933029609626) (lf 1859804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 7674593222366639472676) (lf 3416479) (lf 3416479))) (node (node (lf 10403094669) (lf 1026940570734198874) (lf 10403094669) (lf 10403094669)) (node (lf 1548469) (lf 981902372551442508) (lf 1548469) (lf 1548469)) (node (lf 9003074083391570215076) (lf 999895883829346318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244349) (lf 990910677894496316) (lf 3244349) (lf 3244349))) (node (node (lf 1368103) (lf 1135007169977434158) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8412724223781565628506) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 7231817313704694988822) (lf 7584194661) (lf 7584194661)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 119852807864366) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 9298194964217533874272) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 990888685111476246) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155211) (lf 981883683873701940) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 1044959918857977888) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 7305658338692754096160) (lf 7986798647) (lf 7986798647))) (node (node (lf 819738705199775878) (lf 117656804573260) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 1035930175722324026) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 103363488743436) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227925) (lf 12752044070) (lf 3227925) (lf 3227925))) (node (node (lf 990895282450497676) (lf 1144037459110920199) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4765294659) (lf 1080990361923141708) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 122060555796494) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490127) (lf 7969930296323065118788) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 3154468899) (lf 1035951066443415598) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192783) (lf 1022405085738827788) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 990900779739562006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957263) (lf 1144013269854748679) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 837769591349788726) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 15235153968) (lf 5973401625) (lf 5973401625)) (node (lf 2089211) (lf 7674692299359418548256) (lf 2089211) (lf 2089211))) (node (node (lf 84628054252200188107210772) (lf 139646433067015) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 8412697184591615311930) (lf 33539064422427) (lf 33539064422427)) (node (lf 8302034753247350751392) (lf 7305586271203111387150) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260709) (lf 108863462883376) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 1135033558995271782) (lf 15100813465) (lf 15100813465)) (node (lf 125357547602052) (lf 1026943867054456910) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145129) (lf 87970862596116) (lf 16175145129) (lf 16175145129)) (node (lf 3277145) (lf 14765572166) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384583) (lf 8926117934) (lf 1384583) (lf 1384583)) (node (lf 15906250917) (lf 8412535051706494795828) (lf 15906250917) (lf 15906250917)) (node (lf 131955422724240) (lf 1022425976594284558) (lf 131955422724240) (lf 131955422724240)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1135007169977434119) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 1008906378532208694) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388194831515674) (lf 15235317828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 108862389141536) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404369013426299748362) (lf 138547525812302) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227823600260169882) (lf 9371981919621785370682) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 7231844330904412749838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473719) (lf 990910677626060856) (lf 3473719) (lf 3473719))) (node (node (lf 55528894308389) (lf 98961147199534) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 122058542579732) (lf 1941707) (lf 1941707)) (lf 3424613))) (node (node (node (lf 2885787659) (lf 138547525812270) (lf 2885787659) (lf 2885787659)) (node (lf 11142049619144025096206) (lf 1026919677798481972) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 7852466197) (lf 1022405086678351898) (lf 7852466197) (lf 7852466197)) (node (lf 8389566565) (lf 108861986488346) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 1026922978548154426) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 9298167919530025418806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 5903597691702104670220) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 14832328845) (lf 1080983766396960858) (lf 14832328845) (lf 14832328845)) (node (lf 140200551866551) (lf 1080981565829988428) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 101164599672846) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 14899707964) (lf 3473729) (lf 3473729))) (node (node (lf 88858040197222780681601030) (lf 981886979388424238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 9371954915616207143002) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 6493974572352735019030) (lf 7315693645) (lf 7315693645)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p34169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc3b591198d6e1b7c32f8342a22f1f442905115a05220a284dc6bb213540ee35d815d1fea0d142eb903aa22711b426b51118792338237fc7c103721bfc3e78522a21f20b43e8510d90521e5e41c8796a147152c851510b81a202ba884c5e90cea13e2883c2890735441608a82fea2070f242be50bd8fae42f2880c5910c69431e20080768ffb1f0c3fe90c6a1ff163c32350fd8d863f8c1ae8fe705660ad4861472f904a1cba383c70700ad3f8e36185f1049609347f150fb8ffa20b43cc47698f9a1da2873c61321cd200640085d8a1f3189c37450f7822a395287ac3c91b2543ce1e48fc0a1e31ad434c86e0a1831b0c33c82b3056a430427d50ef8d8613d433c835e8def1bdc41550ed887618da858c6b9081e180485850eb8cfe410a873c6b90fae439c85e50e98ef60e6a873c7c10dba1bfc32988290d8d439641c87c0a17b1ae426d84d90b9e42f2371c6b70dc505ae361824d02d60d72871c1b90a45438630f86e2a1bf20ac416877ca1bb148c86dd0270f2d1f5e35a883710761bfc37b88290f86436a37dc6fb0fad436e26d84d90b8e195c36350d981e6049a86bc4bd0931384e08a81fd1c2543563109034a1a71adc36390d18ea2433e35b86970c321b7a2c0c54b0b01433630086cf8d021b3a865c22f045215c2864c5530aae082a863c4d70cc217623fdc6ff0ff617623e4c6fb0f913fb630086b7218e1b1c41486ff0f8220dc7f650c78822187c35b86530cae1b7423084d6a18b20b43e150c3882a4306209802a88c311843e150bfa14e20f285ec65d0db942ee2aa8557005542e634c86dca16f20c43c9c80f0f2542d631a90b3905620b440450b190761bdc3e188370dfe20a4363865709ad42be30986dca15b154434886090ae142162a8860b1d491d4684588368dfb1bf43a846f98d6e1b9441e86f90eba20ec37b876d04820a84842834321570e3417c50a98afe1d2e3a590a790461fa2852c24105013fe67fc85d8a1470f242c050a18fd6203c3dc509f81ae0a62842c6e5210a0a0284ec80f1001426e1508342a133175c2175097828e047a84ac469092d1b7635b86dca1271f0441c878ca12309041468280a11f11b420884dea11b1f04845c83910514226407874ca10f1adc12082870dca42163a6880f107d420e05a80b3003e01ac090508181d6042a383c8050e0d41fe158867b01ee0c5a83ec3a307ad160e0268583041541ee01d8229039e07d2177c30906750b96172866f05dd41e6026822b041141de23884f481df03c4077867aa0eb0a9c1ab5073854a0c5a838c3f708bd41be299864ca0d703b41d5906aa0db127433d506b89de11ea834c039029601da82ec58507f64172833c68f05d14196297845c9db30134122820a9da708ac114826e9da33b441f183e11da53b4676c83e91da13a9636182470be53a4610b821d1d213a5e8328ea5042a3a5a832c21b04423a4282ec04d20b9418e1838380a0c301341168076a0bf13c42f9505d841a00a41ec505b895219ea82cc04f07f601da82bcef30c623b9282ac6c30709414e2a990518d7e19ea827c68f05d941360b7817305d91cf6413873ca097053c0e15049809a08ac1074787904a1e1a823c76d105a1cca822c6b5207e136c1a287c10cb2410e37f904190521b3281fc6b50ed61dcc37f86fb10521f2426c84db0cae171c366503d815206b281dc66509b940e6123827502fe0d7281bc6bd0c121a4436950358d6e1a6c3725033880a01da818d0310d9a20a437f876b102a0d0c2ea8666a06317142e48667068640be40c88230edd40b603584d2a0571e542ec86fb100540a641c876aa04f20e43e744618dee20ea22dc45b00de11827f0cfe109f5409621c8522a0470c841cc5021854e0bb280cc6bd0c1a0df434586d2a02312f428e500f8aa215ba7f6c6b70c3e104436e865d09ad3f967f287c90df640427f2cc35201e40846048fe518661a2c35e86b720323fb436c501988d640627f6cc35201e40846048fe518661af435b85e1173e103c26d815702ba2d6c7f6835ca0433f9461986d58d161af436a47818dfa1e0236ac5010da940464209010a03f0ffc355501d82ba0d2a80dcff10f9d40662808c09173e103c26b5015822a06aa809c68b0d7a183436c4fe58d6e404c5ad8fe50dfe20a434083650d953f9635b8fe4a0271adc80988290dfe3f9641b8fe4a0271adc80986b7202e055c80a86530cae1b8441d81690dee30243e184d8a02f1b0c123835ca02b1adc0ab86c70b86171c371883b02d21bdc60487c309b5404e1538ab50d060da4365500f986a1adc8078b5b20261bfc414837518660d84365868306da2ad2809c837202330d435b8fe4a01f0d8435b837d1866403c41486ff0ed620dc37086e30cbe17441a1500f86c21adc365868306ee2ad2806c6b70dc21b8c32985c30d91400e1a286592005402e41d9009905a1db2803c29f0685401621c851ca0070d1c2e486c8a0031adc3e087c30dfe1bdc414883b0d8e170c36e4fff848e0d6a7fec2ad07113fee2ec883b1ff320b43fe4fef8d723fba7fbc3a307ea1a341de4ff58d7205741a34ff38ef63fc641c88369fdb1ae461a840f1fda20ec37b87c31fdf11ac26b4fed855a2c2c7f5c69b0dc13fa637d88409fcf13e433c835c9fcb1b8c30f8bce9fc713e47f0c47708f200aa7efc3a907b93f7620683c90859) (ReplayFast.packedGroup 6 0x17f433f862106ca3792456c36d007200ec451c68f20410d3e466867f119d005600a805900ce004c45182090e9a00f48c0896500b2019c0098209007600f44708881135e27041c189130a92187434f81fd1e3a3bd41b282410aba426c8ae857e802b0194031800f002a0d3c45690f90c4e070c28484171d490d3e456918d21f2189c1a748ad807200ec45e868f232d228e01e91812326229c45e85fd0cfe43e401688a3129e226a451c62700b2005403485a90b12161c8c483d4913722241b2800f00c6016405688510d6a004c033820b112a228c0dc86c91ace20ac416877d1d4e09ec1cd4895915a2224008800f00b2005403485090a16226c0b683d9112a223c0ae80a907923542001c0b1007a460402c801300ce000c104874d131a37bc7844f159fe60e62784c6db00ca0ae4033833b07061a0c1b488cf06423d5a6f7c0650572019c19d83690d06233c19083731ea1233e46688cf0bfa43424c6c05900ce004c00182090e9a019415c833b22b245fc4b288e10706220478a89c092cb0e048c647e18482426a365c6b50d951dae1209006869f00e401b800f002a1dac1a8834f033217cc27184168ed700e401b800f002a06840cb84e506aa105c2f9474d8b52461a001c2b901621ad401e918100061f848bf876b10de23fc8a5874c8ed706cc05885fd0d061ad401b803b06d243443648829105620e4416876b0efa0e6c14482710d9a08f480389028fc34564001894f007a46043f089ae929f00b44a747e1a2b2000c8bf87e1129f01940318039006e0044007801521f2189c0e1850920de14b40b6819f082e1fce12885f28fc302c41b4917f1bdd000e05886b5007a46048ac800310de0da43f089af0e9a45fc47f474d8c4200f48c08241053e0d0c3b88775101e1e0c3a68843219e26942d491870d9a07dc14482808fc30da435a8039007643e401688ff04820a7c1a1876b0eea20e43c1877b0f961f844c681b91b7e0e641628e988fc30194031806700d21424285897712ca253c0ae908e8d9b16a4193c6250c9100b61bf918c800702c4366908b0bfa152434186b5007200dc016803b007a18b41b490d11d323c246e18d150d9204cc06088311056203c41687e10efa15842c783ed23160a241cb83270b421fcc3fb88210f9a1c4438480990006015a845d15901621b348bf83691bde43e41b485fd0a921a0c35a908b0b1e45d2845d19f0c4e018c034918b0c8e09442f9919908b9410e23684d89bcb09046d8c6c92116446a47cc80f0f391b3605885fd0d061ad46f285a90d9a21cc1b4917f2086240a366c059016217f434186b500c600e401b800f22b20da4868917f1bde43e431380ad233e4684128864d2346066429586cd105220ac41c882d0ed61df447c8d331b6206946df48f986d21ad416282bf11f246960dc8398a347018c008800f00d205b4284845ca343189c01c80370be646840cc84e3001e005420b48f991f221ac1208342a343004400784f102d9467e01c80370022003c0d08197233b13940b64def8bfa1a0c35a8913208622026f2c0b11bca15748c582890bfa00e41b486830d6a46746f7504384820a7c1a190430ed537968c582890bfa00e401e83690d061ad46f2919d8d920b148cdc8350f020e5a868c6b521a21b2224fc49f0cf5466600780150a12105a8c9c68f23253c560fe83211e29465e153836f05d9465614e832105f1463e2f3864ca13b090414f909d068525768448770816302c401e9181231e26aa058c95d016140be8178666a32700e401d82a5232542a630e869f03fa42a4142474790721d1a8c9c33105d502c601e8063001e01640588d90996708546595167a2ce015a8c8c05722ce02724aec95d10f90e5616282c70729463e1db8938921b0dcc486517f806e00ec123917ea31b189c375495d815225728c5c037007619242f38270a31343e489684a3060e1aca8c3c6250b114616814877aa307132435551818aa246023f4c7e910461e6a8c0c68d0b6615ba8bfc37304e945f60dc8ef0a2f7203c3f051798c3215f2382c8210e0a015a22ac4550f4b1e9402b514380ae450c0f051778cfe17f42a482eb05d2076c1b091758ac21b248b9c7df104620ba8b8c14500ed45be19a8076a2db455c8aa86ae8e4b2094392516b89a201da8aac14f22a9205e41688170ccd1c76413871ca2d3015c04c91678e1e1c0a38cc7570f9a1c628b2c4d122c7116403b47fd905a1ff28b0c2fb107a1d76411875ca2bf1a1c40cc8231032199a38bc8250e2d457688e8770a1431a7424b90a10af9456e3d1870f904e1c3a8acc6bf0d860e1c66b515782a2455606d8076a2a708dc2df8648a2a3100c355514f81ba01da8a6c0a104e5452e1b4836514dd45260a986aca28f0f244a8497792f225dc03b514580ae078c8a1c73d0e054506804875a878300f41e047a58e0a20843d2513f852e01da82ac6bf20a944f60698076a2773fcc1cb513982a601da89bcfef0d02171c36344df868e44bc26f5135a21213e42f9847908ee0924122802aa26703740e1807308c53ffe1b98ffea26305cc0c08ecaa25f1dd43c187caa25b1afc31486eaa04f148c3e0d0270f8144163509104a257036c0e1512990461eda893c6150876176487d842ca24b1f643cf512382a608dc06f8076a2431e0c3ba511f8ebe447640787eaa13b176484e8770a237)) (q (ReplayFast.packedGroup 6 0x1d5a3a2c7cd0e891d063e687408de7209c3794279904a09e23a1c8250e85199e40f86668f0b2074333472d9036199a385c8150ccd176640185d88e131ffc2ec43a18f0a0e8209fc72d027d015e38580568e071c2402b47018e06015a37ac70100ad003637a800c8de71bcc0065187876e17fc3428427012e09d40ed85668eeb1dd43c188430db946060ae83450cca1adc1a385d70cbe174436e910f90761f0e41687c309b9438635b90e086871aec1a1434b8d760d2a1a2c6bb06890d2635d83488d8f1ad436344db8d72136a26bc6b909ad136635c84d889bb1ae426e45618a9215822b2c5490ac9158e2a485628acf15242b3510b809e443a847c049211d425e0259096a2131afc8c650fb8092442a87cc553230d3ffe3618ffea1b31afc87c45838456160a865c5512195420601c9080a0fb013c83e50c980964362845c61f217141de3609076a0eb1b0c83a505d845e4172104c04d0411082e026820a841b01341064211809a08421ecc04f07b10f7602783dc87af013c1eb43d5809e0f521edc04f07b51bb635f86ec8dd71afc37546e98d7e1ba2377c6bf0ddd083e026820e89ef1b0427b44f58d8213d21afc6c306bd13ee36084fa89e71b0427944f98d8213e20ecc55703b10ebe2aa83ae816b012405a458d8aa61632090c04b0241048e0258122824f012c093412580960492059c049016502be02480ae821700e4085411f8096047a2b8c5510ae115d62a885748b17154c2c545898aa616222c3c5530b0d07d601d81f4877700f41dd43bf807a0efa1dec03d07790d5e361835686b31b0c1ac435b8d860d6a1aec6c306b915ce2a885728aef15442bb46d98d7a1b6236bc6bd0dad1b4e35e86d28da31af436850078d6a422a7fbc6b5200d238601d88e09fbf180c8c047fd8d8244223dbc04d219107e601e8ff681232c2c4fa809103f2163c575869d0c3a2b8c05483c90f3907e63fe81f90f6d35ce87d85d88fd7057481f8ff48c570f2457141f980da182c2e04091812207e4315479f8a961a3435784bb08d242823cecaeb0d6612ec23484970f72203c3ce843304fb103456b41f995d62c2c1ed8ae307923f043738f8881232c2c58780911ae609f40928aeb13ea2c442a5869d219e20fc40787eb0f3e07e430e857d1fbe440c0fb88d5232e2c142dd807723420e246f780cf234706e476751a1816e235c46983891c6e3e2c0888454a32f17f433f90d29fbf0e247ca4d738d7e27d45758b0b07b62b8c05483c91b2a33848cb80b48ffb2bac58583db15c60f247e146f18c022b5a048c0910ffa3c4c107806d0de11ff62c787b700da083c78c83931d4e46841c48f1e8f6f27d45758b0b07b62b8c05980a907923652378c9f515d62c2c1ed8ae3016602a41e48d7284f31bc400640918b1e2c2c587857904f2024413ec3891e7102465858aeb0d3a27d430e86bf0ffa1ab411e827d0cd617cc7ef8d73012202d213cc58f0d6612ec585857915d61a744fa861d0d6a09e43fe8b111e3a20f441187b721291ff635984bb0d6a2bac35f86e90d5a1a3458284d30bfa14242348ae315ea125c20887fd0f69468635986bf0dd2467e29884d288ab0f8c22a5199834a35e2056c0ad232f023c04885f29cd339a475381a51ae1462e6d381a51d1d46261ec8555075619ea8bfc5eb049a092c33d917588e611d4015516b9d8a3dd428d8f7aa2bb3b147a883931e69446e013801f082d3fa61d68417003e11ea3cfc6190afd1b9635b861f085e1b947f4879ea21f0ea41eb50eb8cd61aaa847c091015d422e35c86bb1689410634685510ae21ab41198964a0431a342d986aaa00f1ae435b8c129abf357c7f9c04f096d3c7630e86970dc93c262ab85eb03ea09c277ac5490a9630a2763c40d087210ba731cf6507263bc272fc6970d322fba703cf2704f636926f7cd8b04f63c7a481c3351205379619a811b063115be346901f0add253e08d894e9bbb12cc6edc66d0d5d36c6123837302e209ca6afc4b709660eac1eb49a58752104c4d285169aa3151c698c4cf22d527060a381450d5d269626684b4931b19bc4b2c6ab0d5a054c19d494f899a12da481c33300ed23fe2df83330d59238602f801b03e9233e6988ddd0856376a466cec71aba10ac76448bd8096013418e48a79abe381c0d48e5e9137398c70681a91ac522562a5861d0d3e2252444c5fd0cfe0904444482ba21e20aa44ac1fd0afd2226310886b8d6a36c2433c66d09421aba41bc67f0bfa1ad4820476d8cfe17f4364c6b50d911d362a9874c816314ac0cc40599e0237641628f50800702c401e918122b2000c8bf876d00b101963ae882e80b3154c02c838119a901660328063001e01648c988a710a222242fe867f117a43e4056889b112a070a3b6c0b10d0645fc0018553007a4604032806322b20da43b6886f10ae21cc2fe90d1110243e441b81c310d606e465048378a12219c42f815d082241123b6c0030bd600ec01b917f01620da413882890d061ad401e9181007231d465782c5072e1df4416882b0eda1b243b585fd11fd0d3e2088fee802b00dc01d8274800702c401e918122b2000c00a917f0db6016400980671112464c10483830e9a3c7c1a7886f10ae21cc2fe867f0dbf0d94868434f869e0d9448181fd11850d3e31086b5069e1a6c0fe86df134a20dc2fe90ea91131ad445388511112) (q (ReplayFast.packedGroup 6 0x244585868123e61b1c41490e51fe241948678b10a3e717d42fe8b050adf16e42b751e98d6e0a7c36e88171075479e3e48784a36b0edc89b4ac78152364a048cac7236a479c5638091099247a28f8c0f323df051408f51e99abe051408f8815004e0f5a8f3cac723b32b5c57e8ae308b610e47e64ac7958e2c2c8ec8aeb23ca479c57a8ae307b60f248f48b0f0d1647b627e91eb8c1a1b428f4ca631f123dcc1b98384a3cf135428b51e58a122bd40e68ae2a3b32c2c8e5c50b0a0e472a8dec23b0b812b1e8de8b111616433c42086fb15fa2b8c0dc91d894c70d841b4836514c62b1c8f1c169054e405a8f0c68b23b7183436951bda3b62bac57e8b0b15c60f6c1e481b91dbe44cc8de8fb6a3bf06e425e8ee8a22f20e488b51db95fa2b8c0dc91daa3bb0dbc1ae51dba0ca43943e791d98a4646f621c8ad691af197432984d70f9220cc37848d3846e0cea0e6c61b0a961a741e491d71046163c23681cd161e1a2c35584bb092e46f43da41cd91a6235c0e651d7882211b43f387ed218a44943dd84dd086606a424d41cd8792186c208846d0d721a742a586811fde1f1c3e288f9223a44a440c8433085a208c2c08497015202941f8821b039a12fc381874503fd475624b91290f89474e04680b49cc7398c7a350a18bfe42828e1d1c3226f44dc82151d183e60b9a8e7c83b218a410a8e6ce3709223e3a8e5cb1115ea433c41d91bda18a46a2854d08d0d9102468de809109a201c485451c98d1a1aba8e3c3b71f5d20e686286f7107146f68de8aeb15fa02445858ae307b60f240dc84bd1dbe05447dd51c5876e12f423486850901470e1d883b7160a182480751c186ea0e028ded1bd012146fe08b87250de946f603884cd21531acc85486ae8de31bc436351bb811a43ea8dcc08d015d46de2c784bb0d6546d65718b0b15d60f6c87951b38d2218248d351b1853e0d2a8d7c1b91ddd46b63e08520a357182c2f951a9a0862b5a8d3c5010da1468e30086c6903710e440d51558c0223546eed08d0d8d10c606980b284fb23e43e34091812210d44fa8b0b1bba10c4588827d15c537766ee80909c0f1bec28e4ddd95fa27d42318ae301ba034c05481b91acd2356236879d881e135a13ec697015209f43724431812227d45858ddd15c62bac34e84350c3a02a41e484310f36429c3ce857c8c5713fc279457b9d1a068c72a4091812218ac58589f50c3a377457e857b161e45e446a85c122ee01b411791551e8e02cc7035155a2aa27d28d0c0a91b4123568bc8b0b13ea187446c88d50b7601dc10791a101a245548d351a1a34645568328ae3015245522bdc0910c56377457e89f50d0215ec58285fd0d8e20a4872906515c602a46d290830d022c142fe86c7105243948328f651fae3d1c1c68e63031a3dfa832c50d20c915ee34086b513ea2c2c46c88d50aa21a3435686af0b7601dc10791a101a215ec8d3cda501522b8a2bdc6bf0a961434251906d15c62bd414d80a908d60d3c6ca8d710f8a15ec40c51a1a342468e7a38e07019e398a8d0c4bb0a1a2b8c57a9191869e43943e7918d837214828bcc68b0d5945de11c85c0a2cb104426b51558f8e23e47638ad6a26f12043d687c49bbb142c26488151bba0f5c89ac027023d449e079811ea22718048694815896e12c423a811e8c5702444fa8b111616205441f917b0c5617d48898b0f0d1618245828ad70d0a0edc356858f0abd444e2fa91038d02434a835c50708e213ca315c9f516222c2c40a88410df620ec862862b22062c3a315c68b0da21abc83584bb0c55440e58589f51622205442086fb22061a3435784bb099218ae57e8521036618aa881cb111616465c58250a98d1a1702850c3b70abd421e120834a8f3f069c7784091812227d45718b0b15d61a7430e83c901521e7c3cec58f0f391e7e5858aeb07921a743ce82390f3e1702841c0d1016518ae1c491a281232364048868b0d5e1ab42c78b0b13ea12ec575861d08d218ac7ee41138222044c13cc2790de941ae27e906595ae2bd4821c40f1fdd11560238454a07300bc8c8501d8d6a45da801c6c12269137e35d84de9fd710348934fe78d8640e27f0c6b5206102b602480ac9e1315447844fdd8a96428278ec45722c920e635a9136905b1b047f048278d6a400a2b7c5510add20962a590a890471a7488148218c42421a40fc6c31fcd207635d901c9037186c7ee48158d6e3c72016c6bf00591dae35d876a901f152c8bc480d846e4552402c6b72085200e35c911285df051417748018096420a3ffc6b71fd51fd624e906a8fcb100c83243478d760d1a2afc5490abd041601881048afb152c2be41e5806607920f1c03303c5078601981e0813300bc04c409b805e026a04ec02f0139045e0218116815701040554201808a0802101c045040507fe02281fe83cf00cc0f343cb808e0f2a1e6c04707991b8635b86e08aff152c2bf478f905a1e3a3d5c82d0f551f7641687dc8e1720e438547d990721f923d9c8390f651cc641c87308e7f201439f4713900a1c4a3d3c8050fe91d5640287548f0720143d3471f90421c7a3b1c7830ec51ce63c187388f771f643dd47b18fb21ec23cac7d90f291cde3ec87368ff3203c40043a1901e0e823fbc80f10191d6641187588f5b208c3d647df90461f7a3bcc7790ff11e2e3bc878a8f9b1f343fb47578f9a) (ReplayFast.packedGroup 6 0x2c8296bc37f0dd54b562f3835e904f0d94413528586ca4a12969c4d50a094b46156867aa59f12ec57552b78d1e4ada964c7cb0f92448442092c8a59b057494352cb869e2f4a964c6e30dc2174432f834aa58f0d9c3b552c58c421b8a961c2a520cd4b0634086caa57f1a4c36952bd8d161aba95dc2af04154ae6120881ca56f0cc435752b58b921b22959c69503e64ac6152833105cd4abe34a867aa55b030404e52ab82ba0d22954d28702ba0d3c59652a7812249e61bf82ad24f21baa3c2c785254b2e9c919c68124654a8e1db8566a4c707cc1764a838712498a3c2c0910a0a142c235925f09ae1f24419878515064a6634086c68f0b20cc35a829d06d21a0c36485c50c024a643c24a838c022a0c1b782a70bea18042fe8b9903e63f9a950c36f20e94a7e5418439151d4a7636385fd210a305a931c36f24c54a6e153917f20e94a663508b7ea0470da48115297a21a495294ad1a30d960da4541529384620a62948c4110c4610ca947c31f0d5d4a2e9458a40a51b1a3c357528b83ee07f42c68c1ca5131a0436385fd210a2fa2943c46b09b1474634a91d0a50b0a849255283815210ca940d17f06b9298e3468a62a4ff174c26b527d83fa386293dc601172549e62f3835f03020d5a93bc085005549d60548824a4e7187c81a52718c0242a2937c1150792126a936c69f0d422fb2935c141023d49a60f98570a4cf1a7c0fe8895223f447c17c52658a961a7c40c5263854e0d62930c58f0b11497e208840f16e1497605486230505496e3858828a4b30a84882525783fa3c7a92ac0a90c463b1a929c1150d42435e23490d6a4a317c4139524f882202a4311842ea49b0a841a2524ba07e0d12924c1470249491e0d687390f954916116820ea48719bc37585e706ad49062eb84dca47f01ac232523d854e0ba291dc373202d48e621a8522a46f050c08f523583e6182c2bb52338c021b1c41490e5208548c60b490fca45f11a4240522d8dc248ae80d8520a453091c1ab5227854e19ea912c681097a488e365921b905614823d2c7a508a5476641d86f70d8d40062fe867f0d8d2bd604780b4839b091c83a4091a3b207340488af5162313fc7eb4ae388d64002048c091039a2b8c90491fb162147660e691d8a4330e9c1dd52098c521ba28f6c6891031400634088392002135c41d85cf0db9432e2e786e295d7163c3554ad78b1e0f0c2c34a638b4e125a254c7c909b1073657184a916220734531868b161d298e30f867d0d1a2c142fe921e93eb02a46c544978b0e162c2ed90cb241208220e6c1cd15ae125c8f68b0e892f2b8c2548b11039a2b5c2838aeb211620ec37b8091092e169c58285fd0cfe298c364449795c612a458881cd15ae141c575908b10861e0441d86f7107a44a441f90890d32024430f86ab0d5a12ec18f868108d2125c24c8a6307861b241cc858b0b92069c0fb828713e92b5e0488ae309522c4430f81cd0d82154c57e851508e219ec90d8b0524322b5a910c7510d91487e363921d90523fc4371521b8b4e1aac25185870b16176c86586f0a43317fc21c840d076e107c3c687971d8e02a44fa52178f6220ca90ac16909f148260e7857089530734286850915d62bf490484a8a4270a7c908c3672415482633e868b0d1a2c3c9048b04a41f0e8c1ea520da34610e4703ce07106512a60e685090a1a12a2905c6c9240b44541a244a9812212a45828ae315d6481457e52098bfa12f43638833240f1bec8c6520595ae480e21c840d235317fc25e868508d2414e1db8481083e37763c987ae8953169c82984a90d5507365718af5039a19f4208868b0d1a2c3c6ee8b04895318a41fc84070b0d073604892030a2e2bd4575846d09522b8c8d49053039a2c128e1c1c10a8d07362088685039a2c3c6eec5fd1bba3fba8d4c4cf0b5e1aaa0e6c68523521f1c8bd81cd0d56163c8508ad6839b1a1425d85290da2073456b858f2385414e31485a70d5a161c2c4822d07aa0eac1d190530aea0b444c6520389522b8c2858b110c3e2bd48d491ff8f92210437151fb8c3e1b8c41d90c5069d472e0d18e36a0cb140c3684b0b9dca3b7c2158d6689532b8c28984a90a1d235e11782088953024457e8af508222c2c2548b0f0d161aac357858f0b4e0c7c58281b920ca1f1c3e5917b0f0207341cc83610da512a604891cb0952235c33e868d160a41942fe8ddc91af1afc35c85530d5619ec2d388d705362c142a485fd0cfe1b1c417846b103147ce0a5833aa397024431485870b4e2c142fe867f0d8e20a487290649617024431486bf0aa6128c2c3858d0d4616c483686f183aa08220e6c68523e5024657181cd23961bc40488b0b23f62bac1e48fc107f247fa900c47d1bd947fe1fb91fd89fe14f20e6cae315ea2c2c8fd81cd15d547ee8e58091099e1bc403a8073102a0fec35991f98d5647d6347833aa3cb1a048d151cba3b21bc658591f523962bac3788b0f23ca1a2c8f68516a3ef182434886d0a3eb472c57586f1161e02445858ae307922b8c57e868b15ae116c21c8fb707f20fec35551cb9616472c3788b0f01222b8c57e868b09961aac20285b908022c1456b8439076e3e9a8f9c5f50abe0edc56b46f1a3ea47cc5858aeb23ca2c44867883b0dee1a0437851f396162bf48fa8aeb0d3a024457183c923e612f43408469092e1b1c37b87b4a3eb)))) (q (q (ReplayFast.packedGroup 6 0x1b1c84691648e77088439d53f9828a04929fbc8310fee18ca860c4fb082a43029fac471096143f627790fca7e7182c13953f18b1e18ca900cfb124023f52886d10d0d8d4fbe28390768ea70894061809905261c3c3a953ed8dba17441a153eb855a0d5a9f4c41f086a191a9f3c5a50c4a191a9f2c7f90e594f8e8bd87c68abf157c20f87958f2a1f8a80fc3c10802407a9f0c5090dd14f7e20083c0a7bb23e421653db82ba4c129ecd1290fa6147217dc6590ca6195c33e875d22520bec24c831f09761aba9ebc15d1ccd3f761e48fdca7ab46141cb53d38d7e4f46152867aa79f184c2fd84490c654f362c782890c694f2e0e78208a79308d42e053c783e6182c13753c582a24f0e06e81c2a7830aac08382e8a77f16442af53bd866241ca9ddc68327730d9c36453b7829a134a934c60b24d14a6e361929aa76b4ec40a38121212e128418793aea76716fc0018076a76303d407b93af8d4619ea9d6c2c503c14eae09193a981ee03d433d53a78b1a17029d2c2a9055e0cea9d1c2b304960d729d0c57904014e7e01780c50de94e7631f86390be54e6e16e810aa7331a542bb472b8f161caa9cbc7030eae0a4a8a2c51b1fa91cee0228033038e451410087430e761bd42cc81e2a3f31014201807500e647e29cad30309a5119606f8464a7270364231539185324e3e03a807109a54c0e0389302a71b05440e1538b853208dc11c86b2a70b14649c2538987f60f6a9c2c07303854dee316851922fa44cc8be937b05121ba42f385db270a4e1c139818b1f954e1e0c68fcaa70b4dec1469383887e112450653818ef60e629bfc18904e14df63188fdaa28b00cc2cb859122894dee3168f4703723bc428c937981b60a6403881c2a6ef08c413a53758326064413a5373831a09ca85ac5f921694dc606f846326df01d414c536da046437c9b5c5f926d31a0c1b486c8a6cf0bc408a92971c954d961528314a6c71fdc3bf46938c1a1a4c36c5361843e00cc021812f0e0d16ee1e083bb09a600742dd8d30a6bf4474396535d81f219ea9adc1d103e94d6629a84d2800b04140028098a6af1a342b85355860a19ea9a9c3110cf54d462b583bc8e471d04391534f80f602aa066c085019a02ba88ccff1205244629a6c77d0ef640247f89118a69719dc18c53498d764d149a3c7f90ee220fc88c53458cb6198c9a1c6dd2683402c1a1533f848e48ec1b982a7056609cc13a933d846207d285ad0b50d8d4cee14e832105914ce606d904aa18f00f486353378ad60f0299ac21704054cce23884b2a66340bc3b5532f8cbe0d0a6e0c031006a00cc6e0532d8e821c0a995c30902494ca638187cd0b454c9e34b90cf217e203a992c24105054c8e04280aea643071c0f0531f8f024c760dc839c97ab0c1c9224785848240f4823834685fb0bf43c2850109fe2f546119295984a2e4c34086010d8e20a47f892c514812f563c2850117aa13949879295174a2f4c30f931b88724c5e0dc929d8dc6406e80d8522a52b1a0494e883b0dee4a52987c2a724752f563c2850105fa30e45d381b9261e1bec291843917a94c562c786b2a5a31b0c96852dd848e0d6a94ed2c521c22892947d28f05f54a5e0a18124a517033c05947858f0a0bf49458c0f0a06144a945c78505fa304486ecb8b0d02180436388291fe21eca393c1050e3a1c9a3d9d0e117710bf617e85010f6535760d48d5ca1af1d6416547b38f0a0bf45c5850317f60dd481b8a37180617fc1db8bb90872103492a9317083d0bf617e85090f0a142c5ee9279012204545dc8b8b181e18043408a3701521b1c41487310362055c98a42fda1ba143427184e524f2024417e8c2317a62fc45d281b9022a1a8425e843921ae1ecc28f42fda4f2024417e8ffea5130a7493242fd8dce4a2408a86a1252e2f0c5c98a410d0210340548623263606bc94e8831105e422447c875d08660f0c94592dd05f94c6e39986f725394a5e0dc92eea5132f8c5d78b7f25124a5c516531988722dfa98bc7970f194c56123837306ba0a9c15a8aa3024e0da471752ef897a4bbc86b5313863e0e6286ec78517f643745dc52e5a5ca024286ec1b9146e2e2c21c90dd24a94c461108706a61f20cc97091e5174d4b56156837f25aa4b5a986c35b0bce1baa985c37d206d4c1e25e85208f0b1e1498391e0a54717fc95153098e261c82983c37d0f094c1614f836306894c0e0358298a6030eac23d52ff881e109a97ec1150d424ba297bc68b0d554aa61ba91e0a54f1a2c36947858f0a4a9c9548b610f8e1f2c8448739224205745e98a51048240f47fa839124b94b2e1c782faa54f1e149658785254e30e43e4884125a74b1452852a78f0a4b4c2858bf117a611b420884d70f8e1f143e590890eba44a439c92a7022a1a8424d83c3079230cc314858d03ee294417e80a90c4606bc96ec3930509492e0ae924a8f0b1e1495487c910661f2c89091e516424b7450b4785a5ee1e1415692a525f74b843e492ed21791e1626a80910f0a4be634d8ae2a5ef135436d92790f094bd60798120a5e74bb426c52f1855a0dfc97152ef8a421ece3d987cea5db055c91d52eb8cba173c26b52e986420a7417d528582ba4a12973c33125854b9615692e3848e0dcc1ab52e1908220cc37186e10b86194c36352df822a0bea96ec36525b709047fa524b86ca492a96ccb2d0872) (ReplayFast.packedGroup 6 0x180c9f3534f81724d3a995c1452655203e34b880eaa2708ac10553cb84524f2a188c0410621319e1fa8c66aa230ffca1b52358d2a48d2a87c3f7221541f61fa907c8eeb1dd484d4ffb8a963fec867550da6ba02540b64d7d834e35f2a85c369051a466c9b551d9a3b240d2a6ac2ab29a9542641f9507a1124972a82d3d528cd540e1be86d6aa0340a41a154ff86f24afaa7ec3a30b0d0d268978348a9f7118436e54f98b8617249a154f7850e175c21954c3a242530aa7ac5b3095944e611b9138a9e7205c3ad82f8a9e30c1c83c54ef87ee0f6aa76c49101d2045aa75c04302621c120f1c21b0aba071c0f154e98b0a0f5aa73c0d32371539626484b6a66f100499b54e38ad607d2a70c13d0e09192e303864aa9bf18b422f54dd803a0eeaa6dc5db0bce09baa6cc03d01b201dc00e83bca06708e481954d7812a024c2f954d5855200aaa69c0d308b9453e300840f083d45060a1914e85ff0a8417f91410685489e3619226a9a348ec75294cf82ca058485d40ad81a202b2a66c40d083d532e8598636a9930a3431a4867896e219c25854c787ee0f5aa62c61705054176304905ca987210c37154c19076402492654bf89ee13e42388514a977050ca5d812108f213caa5ad4b503594efe2fb93bea97b033c8dc54bb828652e6a2992f509f152de238850d09e552d639b8840a96719bc18b54b18bf24eeaa57c6250b0d52b62578120a9570514184811ea9531f342cf535d81f64d7204dc07b0135529e038806d0385026e05c809aa94b00d41f48706a9470fe403b54a18d4e03baa4fc5330385527638387bf098d526e01383fd07755266316845aa8d7034c057519f87f20544251919e84ef01f4062916728d509b613685e104ed095e12b85f28e57045c39583cca92f009410482b10cf5525601383d4a92710041de44a7894e07d22b4c68f0ad14abe15292ae87470e8c1fa83baa9230ffc269546b818a51aaa47c23b00ed52360a880cf0385522e116833aa91316cc3018648a90f4ea40905485861e19eaa41c3f907a952060758120a8ff0c0433d5059846a4162a3ec68f054e41b2008c011003201daa3dc00f002e01da16fc2df05a219eaa3cd3a928b551de1d283bc85c30b440fa42d382160b4c170867a88ab087c019813901921152044c089011617caa3ac4a528d151ce2018147094a134a9a8c40126a151c61899078a8df0e7c2bc83caa8db01eca35c41d013550e63039438a8d3051c97a546786c61daaa32c3790d25518e1d383bea8c314140c09036a8bf039c1628104a8bb01ac039845c8ad315a483d545b828e12940905459808a0f9c2bc870328af1d141015455805207d2a29c4ab01ee0482a28c0f3212d513e1ed83dd00de513601180aea05b01bc816520f87ea483a819c0df2065330e2b08cb98fba1f9a65bccb719720e4c6614cb7871e0e4465b54498bd65122652c331288531b6025804d269531ae6358ca519860b1c636544b81763182a24c27518de09ca674c37d0c1a19ac3694cdd883a031404e4cd9858604d40824cb38fee1f1a656ccd919ba0fa46744ca3994632cc6565447858e4c8299ec0c1194f01f404c4c6f8aa2155c99e4c6b994e31bc1608c6a994f0b0c1628ca69947088410d8ca2a65b4cb40f34ca9806a00cc6544cd987e20fb466c5143838e450a3bbc71f0eed311606080c91889001638287010e221c74002544585ba510aa0dc0632835510e2a88557284d51062ae8c9298f3011c0218c78a87f19d42a9855507ae12d2a1eccdf08fa33c2a1dc46d09b150e614b864ca86f15442aa83bc9e13018c03680d901be3c22a1ac5510aa646f48bb94228f9b1f34381543381b21932a18ccf119d6146c650542f8b2233f2a16c83b20120d12662cc9b198a0e4c65d542b81b21172a14c5bd0c8d4546335840522a1509e11981f4a84b1a1c2ae82c8a84732846638393197d508611d833aa83f15442a9941d80e601c42e0541b80da036c06a8f08a8331f2c8908344a4d310143228464a0bb1a4436c4c6982ce058c01544ad8d2a49a2188c0430622351a253c60b201d0c46188868f008a35c4256830b1afe0c440238d95210234cc6348d9d03f21a343518d9120f6129c6d34c69a10234cc23e8d910622011c0fc8d9498cf0e8c1de44ad808e365425684af1b4912b62568d9d024e0c440758d33008e36540fc847d1b2112b60238d95008a35c482e8da70622051c09180eb0d1e07e4353868d1a6636446bf907b094f35a4162855d11510c460228d71008e36546348c67095a051c25383f92756012c188830b0d5a16148c444ada832359c0a18c6918ce12b483fd3a9023d12b6a0c8d67028601146b880471b2a31a4633831306220c2c83f84ad024150660228d7128320c4c6c55419808e3654633941918d24ea409384ad895a19eaa0cc0451ae250640238d9506220754a09820ca83308ac11694179af20e4c6bf5415845a0832a09c5850d554d4e9a9811ea103050484054118566092c1ab540f8b1a235c2c3540d8c8618f42f950c18cf24302a05c5f104960934416540988da1372377c37f0ddd157e1db855ea80f00940fa54058c4a16a432343718c0a0dc495f540389ba1f24420908aa4e349c446a5221a4421b72328c46d27f5193e32885db0c9d208e2a58822a803050c09053ff8cf213842778fe306bd4ff684684dca7f7)) (q (ReplayFast.packedGroup 6 0x2eb27fdc6191ff553f631294fcac3f11acb0e54fd8b4a53f4807561d82ba4b2426c53e98bfe0edc20786270c0a410c3e3917b0f2642842c793e8ac371f248215615ac2a29b41b48b4eac3337ac7e9847d1f5d585e15381692ab954b6862927e8ccf1adc33353eda9f254b29a2c46122c9199e9a286671032448441e93eca68b17549a2561586ca0d8c55556139ef63dc423e8dd8a86f1004a1b561187f612dab07cf6307263d12b06c50d0dd94dbe037936eac17143c37656098ede0d12b03c1691fc5581628686e8ac07402435d8363053e573440b46ef855a1bbc1bf88bd27fd58062349030abff2b4c1db8afa9d97361c71981a71d9557f62089578abf70ff41e055f98c022e42afbd0e52bcd46b68d6834eabeb06e41cd55f3a6ba535c0b6432f854a042419782e8a59b18a42c3518da31a1f4486292ccaac30a34ab055f187fe0f02815d02b299957be1db8480abdb1fdc3ea55eb9012201c40990090e8e57a63c09582abcb0a34af255e782ba3caa659c5fb1966410aaf2c6170c6d15c601e803b0aed07b62a89227054e11cc940857102ca07b48ba51b588d646d2af1c3b7167d32ce65990ecabc31e4c20f411d823a11d407e55df87124b8a818c3650d6a0a843509030a187430caeec5e90cf556e615086812b71576e1f9949cabb31a3c153917f23b9574e1da95d2a1870aa486155d786ee4742aead4d50cf5574e223841eaba31a0435a95cf88d21d2aae6c5d50cc60d0aadcc4692b714cce2649332ab9704340fb831cab931a3c19886b0a3bb0a9c8ee55c7876e533296fc6a125bd571621d8bbcab870faca4e55c183b64ceaadfc389039956f61b295b78d0256dc36555bb8c461fe2adcc6a11fc156de414903ba05243941b2903aab6b0134027858cab6717c413855b18ae621baac1c28d0c2e564cac19324a2b705a49874283834a135c2eb828288a3456c22855af86e65482ad6c1cf063156ae0e7820aab530dbca9045738c1615caad3c4ff02d24fbaad2c0e70209568e01880350911568621d8a68ab3f1dcc3e4959d82ba55aaacdc6150c691d2e2a5874aa55740a4955400d8e8a0032accc15d1e5644be8979304ab2f10eca66462f876e1a142a4840f0bf645ec3c987f9214218bc20f5595882a104ca6a802b03d20b9a958c68f256137766ee8488ab2709041a35591a23a208aac7c47d1dcd192e312864aab1b1e5497f558b88e219ea9fac50727e9562687290292075561e0d18398ab0b0ac40155583834a0e6aac0c615087618ca1a4c3491e551d2e34e88188aff0a043a5857ea4c342243fb82810c6a07dc93053d584820a349ea8342aa6b0aa4a9a557f81da042a165c103059555f635d87c50f96206489085d5069555ee1ff83baaaf3057426f51d78792475c4115577826e5272a9ac2452a6955d61d39572aae303340ce5551aaa205b29ccc03b006e09b22b8d3992ae215c2957d235095a4abc1d39570aae748d4256957188020eeaab7c5fb0bee2e6a931c02702d91a5634a92629ffb3ffc7fe923aaadb10342134ebb82ee09d2716c17705ba09b2713c0f329550e961d284169b070e3c6bece2d034e360a3bbcebb1afa389a1b5c77706d507361b681ccaad711ac20884dca1db1854876540ba81643041ae55698a961a7c0fe94f2aacf1a141db95671e5711ac7954f4ba2f61e4c8c34f2b881e1372759cf4b1e560e44759470b8e161f6aab3d3e30acd55961d283beaac70ffc1de55618c2e18d2715c5a70b1136066c08ec1034e38aaaafc3a5077555761c48358aab7068c756555989fe4fba2bac3a30ae952a61f894a8aaaf05340855555845a082a7afc7d9100d3d660a381209ba33d7c6e8847d1eb143be87785f109ed554e30d83c923ae1602aa8c02308f5553e35c846b102d553688e8580aa97181c3265549a1121d7aaa3c58f0c69023e8e980b5011e0d72aa2c69b1fe240a436e85d12135550e2e886dcaa8317f433f8560a18719e415590c309f554fe27f953ca993185ca64553daa7231a427a84f708f254ee20a802aaa7311dc20984f2aa6f00a41d5940eaa6b07a40ec552faa5e1b22a99c607048e09baa98c36504821db4a97d115213554b61b286c9105240a434d909b0ba24882a80c8290ba25402a95c2470c0e3b4aa94c24727d5549e0ae86e30dc217442e7865d09bd54961fd83d4a2030a3488055238ea21ffaa90c4ff246152d631080a9296a1b72a8fc2ad06b9330e2fb859119865462a8ec6b30a76193a8b1c45722c5546e9dd9115258d54662c888948227010c089550d855a48ea9d9c5bd276516ee1ff85baa5031b0c94049a5875a26927fdc6b71ff517b62f6950ca3b317e48ec545984365162169c14b05a545fe361917ea313013c8c44feb8bf63faa37cc6210df11dd634d8774aa0b0d8ca82522f8d0248baa64c5f9299151f6361947ca92f1edca4b50fd89c243f29a2c5cb268944de2359136a36b1a148da540f8c52503aa8bc613206953b609894eca9b30ff4a6c514180964502a2fc13528bd51be1f6946ea55f1544957546d817e51b2a23c215288d454e3039152a743086c9d053ad843e4eb21d0c54d074153a61fd94e8a9c708d4a7142e184660b82a40c141290151ce2979472aa2b14ec9e25321842a4c82a0dc5dd28353c262ee8f08a8931774a24539b82964e6a9b2c33126c9208e30d8822a7cf) (q (ReplayFast.packedGroup 6 0x572eae5849aa0570edc8155713848256eab88c4d90cca492ab87d0a9069d55f6abe84dcae1b1a84817570b88d60edc244472781ca04ac39353478d6e187c2069346ae13103c23585ff076e1adc2a48b5b208646d43e387c522f61e4c3fc87ad2142109c20f8619091208841f880c5026e1682ac6c3b72b1a4a8aaa6d54d093542de2fb83b7216e4792b83c6132da95c1694c930790564c1a412c5911049404621f9299105640428ebc69d23ad5c0e0ab84dc84fb09f482150b3a166468ab80d36f2dff037c22f50b7a16e565ab7ed0a12df745cc36456f98d6a1524add883120014fee23593faade7055ca7d56ef8bf24a62911c1b906ca488aa7dcf2b211a4792320c6410be54a463e388f9252148b6af594c8a437189c9f042798cda142413c93e0a3ff0d9436e91b38ea24b028d4c365232306e4812d21b258109f613e924e96bf5b043ea4805a9f620125aec8310fee53225a9c46d02ba13725a5cb57236a2c8a3e6c68d0f992d062d9864e8f9b189c89145a18f9a168259ac68b20c9281650296f916952cae8ff9042963f06e49164a0583722c7c5028b5f2de6210437d9025165528168c88b412df22d2c5028b352dde2d7458f8b2b081a10e48d491b316a546465028b352df22d2c25e919116555be6b778b5d2def140c3064b5ba0864f8c9514a0596b6142c5024b5badde2d745a596f71682143486c8b1f08b62d6c22485011f915bde595834f21ca1f3cb758b1eadeb16cc32356efadde2c7ab79d0e116555bbe8f2882921ca5bbc5a0834f16555bc61fc83d8addf479441986fb10523fc459590e116be5bac5a596ed8a122c42b75c1b920495ba614690eca16342c497086e10f9219743ce51238c0616cca4490210ade191c89186acadcf19fc363882b0a454536303914ca16742ccaf256e5803e0482b71c42b1c91281686c8a0516b62cac054828d1b4a420c7a3548f880a523ab70cda5034e39528d3c6050d16469ab6fc43920215b7681696b6adb71a6485741d783ae0adab6cc29d0d12205ab6bc28d07355b56371883910755b4e30986e2ad371324b4d56d18456074c10456cf91f210ca8a1c21522855b367a18dcb08fa3ceab65ced71dd211f46df5607856a0d7a8f3c6b911aa11b48f346d98db21404b0356c988da459299ed54122e640028b3d16726795b1e2e7857cad8b1fdc3b852b586ca4ad2ab7c40f0ff14ad680486f7256a426a8a9c29522a54a8e34292a28b031a5c2c053338a0e4cca850c68521410b862fc956e83a3074417046d98a020dd40b4835d0cde1b6440f56c3945e293c1e48a26ad8323e492a56bf8bfe5aaab34c2a12cd21f82368c50909fa5aec36896bd8bca4f82b5dc5db27c15ae628586e88e134994384427989fe179427940a7881a10ec30a842f085a02940538278ad6f100c22e460d8c1a540a93fc46b24fe1b242e285c72cb95ad628596b387021bb2b58c1151c6d5a9e03996a68aeb4f2c2ba469386f6140c34956af88d611a45f054b7ac0a179427f94b6aab3055caac46098c1215c2b56d6050bca1404a5b56ab876e5332b54c8310f265332815c40d2055533621c94cc8db3177c36c56a780d6117ab52c5f924155a8e30a843f0c6535ce2068d72ad4344943a7569f8a164362b4ec241068543b62fd90ecad37151425b83f71abd48161b292050d955a661b182c8a48340248629240ad2f10fc31b56958c2618cab1ac43f17494f3625693cd278d021e137827303d200acb1a808709f15a4e2a485ff0d76188412087f8ad2310fc2248b6cad1f112453b51cfa39e1b729a2d3452c95549e08a8bdea0170ddc4f643c5a302402ca934279878a09e2b46d12110861dcc3e4846d0dba173c26e568b887e1472b42c6212d094fb615093ecad13177c2f28648ad0f093c12f85f2ad0b187c513568381da555a9afc54b26be2252b40d11d112959fe2d5862507a2161a9f9c24727e5048e0a08122acfb02a46c4567b81524a42b17d62f2c0959e6a7c9220acef090488a566b848217f488a46d1acd61b42b2bc6252cae169483c90f8acdf0064b37567581ea049ab39c6070c9144561a191150d9159c62fc86c6acdf0174085525b8a92496c800566d8c26187c5e150d7a1ae20ba24bd00f0746125ab35c66d09e5454e11994db22a559a60fe876f0eba0be256bc40d0c662b5c216527f905e20a440c90e524fd599e9d48126aa9b55343dc56578c06595ab32c40508b9476630991d8acab0904b2a566388d2496a920d241069559863008b84a05f0a8435d846b02ba597c26e881d8bae174c817881cacbf0a840ae957c88c3118485c53438c4209049a1565d9032596e3e284d6acb31f1c14488f90c9a10d492756578b4a1922b2ac623081a1feaaddc4112b75594e2f38272aca3181c138564f8cf2561420984faaa7754e4a9d84f2ac9b059c20a84faac97187c36e56498c0e09ca2c0c6190b01591e14f925b277540fe0ae903f25b559161df8408ac87066c0d0808702d9590606780aeac7f2e545e2843b184558b6b168a7cac7b05a491d5585855e5612b1dc38f1dad58e6a5b96378bca5812b1ac5f10826105400a802aac671404a325631ac1a58141a8962f8bca589ab16caa908762a2ab15c3812c191ef63b187bcac5313cc0c084faac4f11c428684faac4b17c427c5623807600e417656218c3e10349a44bad8876) (ReplayFast.packedGroup 6 0x15442428ca5237a100465483fb07be0cc4354858f023a17ac2ee8c1b133e308455685f70c2233c46578ce103be33a4613836926d6333c41887f70c6a0a2414882710b2e062465045978276527466a8491061231f2242c11d0aa2154c2428c1b285e3082242c9cf19fa43ac08e85530aa23324615859706622acc4d989af194a32bc11084bb19d230c49b58683105e1eb44d8890309962fac23495d1057e12124d8c551136202dca0d8f09194233ac0dd8449207202846264cc9994a32bc2ae951119bd273e33589cf283e324465b86af080e33240e19434999319ac35794230a6233e265bc5510aa6324e037806d0b8132462a98551139e19acbb64c8f98d21ff261ac631197d30be65b8c91191e0e3464649cb86de0b9a08ec9cd023a2d8c4e885e30bd219dc2ee94d0823b15446178553186a17a433b866b0d7604744e58687053e273ca0f97690d5e0c6420385c1286a01b40e1976b099214dc9828bf329765abc3a5876e939704744e589cf8cd61ab24e5cabb1396047433b866b139e0bac6498407030a50d2649c11d190319ac35749cf8aa2163c61786770cd60b8c674901d1871272e08e976f0aa230bc33b866b05ce076c4e5858f19d230e42fe867f2df655024e5c66b0d5a047608e833115750476bb7811d0572272ca24823713a2273433a86770aae155404f802b199605fc0c880fd05de33224e5c11d066232946748551185e154c61a97710b26165455d829f04c20c7cbb789cb139e30e46408c931956157466d4c938aa215541df4c818bfa163c343818d03021b24856882f0eb25094640951121d532066498c43190203040999166aee32aec2a88c2f0d0e5dbc6748c390bfa5bf45d3411da8860cc46528551185e2aec343976f13a227342f486750bd619dc2ee85570aaa33a41388c39032a05f404f818f09f22e9c0158c11023a49c45f954438662510abb7c3652edd510e2f585dd288609babb7cce918715db6357840722ed5dae0ab815d182213fc3fe57698aa2154c335822f0d5e5d9e20385c088c7100c231576586fe5d7abb1c4c925ed5d862f085e70c914a6e347962325355d7e28586eca27b100c89e575da11a4b02badc28d1e715d667778fd30a363f2a103c029040e0f5aba5c6a720d95c8e1468f44adc3182c2d39356a15b435c3644fbd86ca1b3a71cc5bd0b7e01da47ecfc91b3e10ac7de48599b4239440d38eee897312e442c8049009e23b4473cfcd1f8210ac6d244b98092216425c88fd009610d4b7097228973146402e806109a6239c42c84bb1c7223d485684b911d942b680288ec9c732164401c4712e9512e6208804f00961f4486291651006119c25c88f090b32164476490180c20174269485990b2243c3408e3890b3240442c88fd00ba018425d84d3215a14743e887cf218a3fc41a788f50a1a438448b50ad886a10fc48485b3215a193c12d90369203018402d885908ba240271cc85911fa12ec90688e69b1b1bdc94c49019202216447e801d0092012c03084bb077a239c21c96bf076e36343c98e39034e1f5428f57578b4e162abaac59114095d4e31495b49de7462c779485991da14a442c5751834e3b6c770c42b1dc146862158d4290b301248d08858ae9f16a42c3505980764162ba6c69b23295d2e025804f097157f64ac8957005555260f991768aeb1a342ba4e2b9c56182c2d393cb26ad15d62d38574a947124472a526b87223daa855c0eb24d5429602794a28ec7188c15086a103fa428c3f387ef20121bf43b187e11fff42ac8524f7782d23ffa6ead1052a920a1a142cf6d1baa11f47bb427f850a174413f5507ae6e1044120815d2bfa13741c895070f8d5cee30e973a90d71884435568d8d325a32b9ad735107d5d26284953eae8f06946c4554388da5a34920834b1076550ab90d721107d0f661fb83d8ae8b163c41142ff822a0bfa851c69d2145575634786c10bd21054aea55dd8d82577427d50c38d1e1b04238850d2186589a333c4690d32199ab34c4ef0dd147b634f96689feb11ac8f6495d848249744ae8ff4aaef0314abb4fe181a20a62214c6610caa196c3318fe0884310a42e38420ae8702841365725ae4a20a29a0d1e522e64a8a435c86b2e8619649a057438dba194c43557418bf21b222ecc5490bfe10342ec573f8f9221043e59121265d5cf62c6858907525492b9dc7e103fa2574140424b8566092c1af57399c5e069c6c250a38c36428a659c28d19655cd68bd92a2ab171b04ac54581a23a1602a80d4f92cf2540436445758c524b342ba8588a5df04549774ed39da6083aa7bc623015253da714cd7f1c52069c75e573183b65cc28a1c04522853b1e35d8ec6ae230574b8856e7837217f421c96e6ae675ccc26e4ec782ba1044b8987710f8e5cd26b9c5490bfe35cc763573782ba104481e8733218a4024b9ac4dd0cca421ab99c7cb0e7206c2b98c28929b54a460549291069d1e562ff87952141595635d9654ae5f46345b2572d8bfa4feab95c6470c92037c22e57299e76157477f572789fe41aa910c36524415c967f890d4ae473f3429d8ef0a95f52bc5025721a2f64282b8fc1571505589627f9624ae3b187c31089faac4b05a4b1291dcad271034b49571b8c4a2942b8cc8292d5740a47f8932e8f2b1e54b55571789f614b427c4fef9fde5c563e492e0a65f1b8c37085d1265d))))) (q (q (q (ReplayFast.packedGroup 6 0x323679d841d1a35322e342970898ff07dc3a64c7d8b521aaa15fc2bf091131de02191be98e311249fb4c658a92457a631c5f90d9d317e0d48e0e98b339746ae8e0498af5c448468fbc98971a04b004c4982ba3116a0c84d898831a0481846ff8dfe0d3a61dc6810bf24fea5f3c5f92021273e17d87c48fe33b54ac78dba8f1314048f5472b8272373a391c3c9212915c634685708d230a7c34486012421182634782a52b1515c630585708b3f1a443044597853e0d9cb3c455f8d1e0a94b114451813610ac22843d9a75a1c8ca2f42b1a4120f6a07ec2b101f9078e0dc922480ab1a7c9af40518bfe157a004c1e30012014463b818b18f50146004805103c6060c0c88c9a80a300240f1805102e205fc64d40518012078c33a867701fa014402a86750cee03f4004818b07b206a464243d9831601446314055988e31fa028c0370aae155482c400983c617ac2ee859f018600246469373197500266208c3b0fe20f644e7859f0172078c05b8cdf076215442a98c53188a00241788c7d209631dc62a8c99193e30f464a849117ce165c8dc825b288a065a004cce1188a31046298c3b0fe20f644e781e300a2015402980b719be31248258c99191630f464a839f09220f3439587890012515a624cc45139e078c05b904b18ed31166208c53187646223f8c6750fe212d2620cc3b139e167c06281e3016e337c64b8ce30386052423e8c70987702dc4e7938d03c632824e7c59f03c6273c61d853b0a5e327261dc0c519d5273e2cf80c50cea273c25a915119d5273e2cf81e3139e30ec6228c4118ee14e463d4c45993214e46774c418186078c66f85510aa631046468c9518a633842488c3d16fa0edc5f34c418a7233da61dc59f018a078c64b8ce50a5a339a4e7c5530aaa0f723f8c3f7287d167e2cf8cdf03c630fc1d88c4b18761fc429889ce9877337c1d88151139d1fc60f18c3f016e070a2cfc1e3187e061c62441e383c6030405d8c3b086231120f1c1e321d602dc99141e38aae31042a9951301764dd48a88c5f19be31046298c6504ba315c2ae805500a631642bc859f0fe21cf40f1537f8d360a84aa15375810a43ec62051518aa61554a634c53880a4542620cc53019a31029a5c3e30e0d49de1f3870698f312d42874beb99622fac63c501d80964072620c0c7018231028cdca83070932c6023804519611ede10987b7194543ae064944aa0d308ec8344cdf99be544466f943721d5462633586b0a2df050c0e151518aa2154c8a8516787ca53828a8c64522ed2fae1858beaa27f11a42444cfd8bfa19fc8684c3599fa30d467550bb971a057459150ad8096013c25a5059809249da80ec0eb21753c26075945a87b3154c2aa83d899e31c3c6534ce184561eda66dc17304e533560618ca6999b01ec04c400ba74215e400583cc999714bc2694cc5816e02ba62dc0c50e01001e003809885d319dc335825b05d231ba629c0bb018e316a623cc47034606946294c7d8aa6155c115820c98db05448954c4798ee06a462a4c4380e601d419d4c3d992a322c2bc8c9e97d7154c2ab9414979b1244a4e49cf9886311c23e8c3c935f33f466f855d195d267e2f585dd04e9245e34289ce918317ac33b8bcc823b33541c48ce91182276448b899f023a178c2ee89af18da035ca1949af918226ba4d8c36316c9230648b89b111822fac63e4ca586d20d9453a4c7d832233ca5f5c99f023a245c46085bd06620ccc0a5810b031e004406b8bea918331f448b899f023a15442aa8333066a5364652826129262302652c5e30bba193263ec917023a178c2ee8c7d1182098432448c1922e00dc4cf89b1199a0da41b283310bc617a433b85dd14ea2304a684c7d933e1aa44e14beba886267a4e7c5fd2df9270ea1e8c74922f04744cf8beb194a0cc4662831f0bd617741388289122e273c5b28a552a0a2af248bc99f066226c408e86750bba154c3548c6d0096013c46089c31106245c25a946712c225c4ac88770939f267c19885dd0bd6329408e827105120c7c63e85dd0006273a662c297199131b619a93b2985f03743264beb86e617ac4cf85dd194a09d24cfcc6d17d630bc4cf81951989267e4cf8beb199317ac2ee8270995308bc1054beb98da2fac6508ccf071e331a5f5c37317d60472636c5530aae32a4a898c6d0bc617a42f586770bba0c546648387002a5342664c1732a1a0e1a654cca90bba267c2f5826e9953267c2f585dd26fd323e0a886ae933f323c08e866b0d5a00ec63685e30bba19ac2de85bf2872193403b89c1133d323e6409515023a19ac3568645284526c6335858f13621ab2644c03b046244fa5f5c677052a1edc1c383149363163c2ee811d0bc61924144831f136204742ee833118fa000c5f54c7d8aa223044d9836923361db25f5c11d0b1e273a5e6d4cf06b9273e2f185dd0c8e454406f89029363163c4d7c11d0bc6177433589d913aa191c32488ff0d5a454406f916e933f154c2ab95132695165ea208c88890b08d482c8407274d0fee2ab8555191d04762a88553139e04748de86a9194a10046788cdf0bd6177423e8cf726ea31d208ec9cf023a19ac1fd86ab199233f21fdc6770ce215442a9866b185643ac26784c923122fac67083c917990b2614f8367059104764e785510aa61214a0f91bd0d5232dc202811d038650c208ec9cf0aa6) (ReplayFast.packedGroup 6 0x216e153885a865f1a3c1974fb58d1e48f27d3c68f244d3e8634793c09f371a3c9e942e78d1e0b9a7cbc50d100519a6334866b0cda0b4a77bc6b524b53b861b796169dbb18448804e45891a4d9a720c29f2d3138ee35c95ba9c5b180ca7e4e0f86ee38b2317c6b90c5d17b62f485ec8df31a6c37c4dbb8bf6565a6cbc003080e08e48ab4d8f81ca04126aed45326a5323618591ee96bb03249a54aeb8dee402414f93bb0b920d0a56bd7252345275634c9500939b23e43dc45d58bae175435c846b1fea596a40fc169103d271e72881a91b41255e0d28d42924f068c72848fd91fa25044b089cd134123f647e8957124e013c024804b234238fa493c92711fa017402d8049138e070c0dc8d6292af255c47e49cd8872255a4c6c66d0969255e024804b139923f647e801d00c224641de805d00b626340e18956931b0edc4a849578092012c76a8d8f034e38ea47ec8fd131a255c448868313aa20ec37b91a3123127569628860939b39146cb89c780ba016c02781c32ea1263600e957292af249c02e805b0386013c02481b91db63b846b148fd924e263447e89c720ba255c4e4843f139a275485788410df65a2a4eac04f009a1a5cbab89be939b013c02584bb132e14544b78e4709223ed24cbc04f0096265a4abc05d00b6013c026804b0e9a26fc0e190cf037221044ab86fb0a2a11c425a89cb897614824e3c927131a017402d8049009647dc4e389c9087e39246cd81c3034e3b924e3c5b3007a096c327499788e212d24c6d1f712bd249e493894c814b103421e80a5085d249e00e8061124e0eec4c683b7131e3f7c4cb843b1f95263602780491f42363c2158f9691fb0124025851311fa26344ba894d1356255c870883b218a271c6a281a32ad5271e027804b034e39042158e469357017402d81c2931b017402d81c303723baa4abc04f00923b8c6b2842b1db923f62898961009e012447e49398092012c3cfcda50f3e395249ad04327c642821ecc1c707b10bae34782ea9257033c8254913828a514c9aa907e9023449440843278b5a0c9a486c003291d241e2fb85f9160d237601780c50e0522de11982dd280e4e6a458c3e9006a032409c8700911f00bc05c86f48fd30ffc1dd83a705a515f62be87e908590c6e18d92bb062d22060dc901b2da521f61f483f11f3521de1b692e690e718543fb88f908762b5a42fc40d0c2a10b242dc68f139516ae76783931ead167e0a291f520fd15ce18482ef0d1e41fa176c03326210aae34782ab05d9122e224843b1651120e3458aea80d3122c32b848280cf000c03b913904721ab2031c00301be40cc89c86ac807b180c2d993568077000c0259170802b1a0485484da802716ac323400f8bb6179c13a40038006018c0338299001e0ddc9cc400f801e163c009803b007a00542b9892a802b004c001893510b60a34007806300ce0a6401d803d2e51003e0018013126a0054009800f0b3e24e401bcb5d26d5005642d80138006018c01b803d00ce005400982991919004e009800312ae0a3442f40158026000c4ab885f051a018c00180670532000c031806908be3d02009c003110221dc21d86150b3e21f4300840d00c601a422f8015001e004c01d8067116222b441888f90fee10b431983c30b1e223c966820b10e615e477b48b1807a3e9a456c60126d1223e01d803d0b1e1574ad848819102000c2cf89c70c02003ca8d890700c6000c03382991ab9220603180690006117c21d800300c6019c14c828d1e81005600a8003139a003c031806705322202445c1811e89220600a88810b3e27549b588292052519c6ae891290a317e4a8d400f800622c4428828d00c6019c14c800f015e223c0548d788007167c00148858e9a16a488483070d591dfe120973a8b3f018c033837d2732215c14c4571ad7e424c1a7455f83fa428a01cd47f0cf60b3c4c6401580c6019c2cf8299110a00e42cf80630076019c00a82991dfd00562af859f138e0a3400a40398abe167c4e38015051a157c2cf89c700c600e401d803d00ce0a646e5888b116e0b1c16283970ae21dfc4d587f70bee5ca464e488b80c6019c2cf8299002a157c4e3975b0db6464c456838290df0a7c9a1459f8b3e000c42bc605254d167e00a86210abe0d841be859f04821dd446e9193116e530c3b5459f8abe243200ac55f10fa00542cf8dbb0c0a4afa2cfc0150abe21f4031806706f2383a00ac55f10fa214444588770c0a167c1b08015048e0d8c42b459f8abe21f42cf886f007a36ec7b883b710b536ee2af837d10f9222e03180670c5a0a642af887d110b0df49cc455f8abe22b444588850d0636ec808c8e52ce1222e6dd91932022222c875883b2da543ae6dd86f726d54046808908d9076416637b91e4a0235b4c6dd48e59052230e7f896d28abf157c42d8dbb0ae221bc85b885e8abf36ec2af88e511d6230a472cdbb0bf22392442cdbb110a23ae34091d88abf36ec2fc855f11cb0d94435455f8abe36ec8f288310fee0a3487688ea8abf36ec2fc88e510d6546c1b0855f1115383e14c93989c0b1894ba7486b848221aa6e7c6812e1d36ee6dd86c50007181c0014dbb90ee188490e91e5126935761b9939899df0a746324ce78d021804854904299cb42bc3a8967099c720fc3fb969499771a6c1b293ec993f44ec3714c9d8c2618d264cc6052a05)) (q (ReplayFast.packedGroup 6 0xd421041f1884607c43c8484b899240820f8c87b03e24f8c49485fd0cfe4f4c3f187b1280d07c69f18933109600f42d990210aca07c4698487b8d02501c90b967090cb036422f485587fa117a426d6a70a7d1f7e119833a8fbb11648e1479186f6108c34088870f220d841b2884d0fbe1f748ad8911243623a4482885511c6213e21d90b28fbb1a0488987dc909b1a0447988991242180401a8cdf0062251c7d393e908ce37723c8c681006a00c442692c1105e20a43d6902900d244fc25d887b0f22226495b88c90fc221923c8c4ff0f2241f49fa891b27da250a426c681006a00c4426913f0f5a213a426c681258220bc3d695a308ce224c426889906de2302449d5a72c4a224a443c68106d2213c019803127fd21ee47988ef09fe13249fa83a30f21213e41792c08fbb1f743efc8472622221a3eed15b11c51e4601a88ab1ed9158e1e48ac688475bdc21144878a063262211c563084627141bd84c912da1a74267884f0c0e256c1ed83c9090e21ec2b28d31052a19243278627086a14bc49b89d3081a1b9479e827b217d159622c82970c9d121e42784d112b613244b684690976163c2df8e3912f63c74a1c862713a5108e264896d09760dec243879112b6108c49b448788d200d401887df0f5a429c2b2848713521a2445a895b2e8a12b23ecccb9101d159634293be8ac7256c1bd85630aca25b43ee87d912171a3435547d9805e00cc4d48591138a1f6449b90a91302486c84589d28fb326a401987d88acb0dec4ad861b006615944e2969f2042274c4d486970dba1f6641f917b254624da2b2c7dd06f616444d4868d2305108e0178035081a17ec21d84228ac7256c1bd8033006a1f644e2890b135217dc2b2856292170dec4ad87d9138a1a3448547d98fb240844d447d9998615963ed87d9104615944b647dd86f6256c01a80330b1e26d44d4856512da208c3f387dd134515962b288db1a4620fc93989d32d3e26444e24d23806600d48bd89a38ac617fc49b45658c3600d401989a313a61a5c36e883f22f615924d1c9a32d3e2712661c033006a15963428564936b163c4ad837b0d1a16cc4e2890b936a236c4d189d321c24c9c41d83c3079243144b693f513021044661959d1215330e01a8cdf25a20ab423392ed09b9268e30d92b710f622d414680a913461bb41bf890b1377519c3b890892649268e28589a2936b256c1bd8991932221ea4d1c96d0a1243ac4c04991851a49d24bdc6191fb9254e077955685eb44a423482f52ba124be18f86b285eb0bd424d46d58d0a330a210c44908410dee497837b12f64fec36a89ba925f4fec1be89ba86f70dec49748ab805e00d40188d23031e378a1bdc37b115600bc01a840f12a6109c3c887ad08d61a24ad14953a7f626ec2ff930b13450dee9fd89bb005e00d41bd892f2816268c82e85031322254c210844910ae26d24a9c78d21ca0d3c4a9540b925e00bc01990a8a80f11acad153fba7f624ba9ffc7ad0eb2568c33282cca7f7254c30093e90f2620c494c53ed8c021b24418879327d145ce2fe876d22e64f4a9f4c02f006a55b28b6d429047245b29f1c68108d6568c3d78793005e00d430092fea7a700cc01a867f0acd4f061b4836514cd4eee1198573828a15ca9d9d447058e1cfc80ec7211b1d000e001901ca27b000c89e43fb80060fea71cc0031c71430e00190c2a75b000cba453a780065752852c003214948c600192308f9b000c3e651238006448a9d0c0032b511b6600186d8810f000c04353998006502a9bac0032b094dce001953aa6d3000cb2746ef80061bba0f6c00303d94d9e00195aea6bf000caec534b800654fa9a1c0032b294c8e001953ca623000ca9051638006458a8a0c00322814afe00194d4a273000c89c4c69800631a2819c00320654aee00193fea183000c86050fd800643f22ddc0030b754a060019280a2eb000c8ba517f800645fa6a8c0031aa1240e00189029a63000c698516d800645b28abc00322ad2036001880c9e3b000c78e4fe380063f8a801c003200520b6001882ca0c3000c830402b800600aa03bc00300ed36c63108804918f05bc4634a15941e285450690eb1421231e0b992e72536231c06e9438918f1a3c0b988c71b62436435686ab0a62412a6d8c17325ce0e22468cc1316b630c2463c0030d1e231c71c8339191d231e02e81c325ce215c2d985a90b7e16f42c7815707020e2445181692d3e076c3038db105124a9c4638861118a25444aa889519725502463c8d112d2231c93a886291a3017495d88d112fa21d408a841108da02a4b9952bb904643ac3f389770fba5502953c98512de257c87589bea537189c1c44095812a105a460c00311823e9a85fd0a3217e422a107c20f248a08bc359527f899214f292dc5490d0e0a7440b46738cea19cc3369666a43f17242e8921ea47b11dc23883dca43b4874ba052278c52082a859c601216548462fe96f8a3eb1ad493f51d78d0a4fa25aec04716b93fd635c8ff4a2cf011c8b351bf854e4a6a8d0c6992a85450e0199142a32717fcae351898d0a5cb2402c699100945c6285969aa2bf1ae4b8951518d024fea817c681205d3bde33f8ef69dbb17dc76e485f8876217a164c683059144ee2f2973ca2031a14b8550eb8c36475a854c5ff2b1941362ff9566a0371a3c8264d8f8256363a073c0e719b1) (q (ReplayFast.packedGroup 6 0x36ac6da4c3d87f20f6a38accdf187a315464b8c950e2a30fa77dc01128f605b26e4cefb1e520b146e4426995fe10fc572425784d2095a79bc5df2b653cceaf686369c0338047a94ea99d923cdc1c98f529d0306947404e59833209840cd4db39cb236cc7548e9307b23a6a796d3c106ca568275fd14b06ca5d5274ac5f927ee3ad26dbce951b6d3ad634197409ad7011c02280411ad53a760108e9c9a0b00c401a802f1a09129e253935b285d34361168303247d34066808d0c9c030e3c7b34d3f808e34fa6dace011b5204bc6da4ea18c5a58b421f968e9d1714340b64d01818e3402686cd010196030c686430d8046498a15bc3530cf507560ea830d056d394e74581a31ca521f61f1887c9d3b00940b64e478446085c74e4df79d02068c7234d4f9a9e069c6fb4e959d423ad473083d91d293ace7998f4d07223cb2755ceab1d7e3ad270ac0431c29387670e83931d6536ae0998daaa867028403b5431a9ae00aaa17c5570cf53cce1c783931e65223e4478717269d385602380451c2934d60218d34a84b01341158076a837033c8b754199d6235e40d38e22a8173ac40d18e22a80f362c76781a71c6d34d60208d34a7ff031405c8d9a8e5704f43954e01826a04cc0958e00a7fb34a46668d9aa38736fc74c8ea71d8a4ecc7084ebd99ba026403d8d909b8f371c1c78dc89a7701248e14c5998b234ea74fcebd1dae3a7c7338ee5026a09da9fdceb11e6a3f3e1c78f309f870bcc1954d179a2e3f3c1f38fb69a2f0fc41f18fc29a173e6cb594d019a0203040648d169a03342c0628eaa99ff34049fd80c5017e33fa9fdcd0d01723582680c0c1019202ec680400b87ce002a9f6ce671ace06a470853e99b36069c7244dab827204b46d553dd837e070403b53d3900e18ca9d3c289274d4efe7418ee5034639229d3d15d27070e441c68ebc9ebb3d741c98ee49c1704cc7054f6f8c5a4e0c7b78a129bf3069c6fc45998b32001269fc0411a7d49de0728116a01f403c6d350559cae069c6d3500f834e394a705c1370256382a6d6c12d027636b2797cdbf0722376278cc04724ed3afe1c68ebe91631c744584f178c163c46346900e9e1b0544a48427787d209da6a2cd45023d3a7e02380451d3d399682a85729cbb39747328225042e3c5a732ce5d1e1a086c7974e5d8432089c1118f109cb73c6410b8f309c0717cc27895f29beb12ac3394d65855a45fa1bac46b06e9356e20795789a9b356c72d81a91c0534ee6fa8e5d034e353262ccc59034a068c69d4d458942521262fcd6518be068c6a24d659cca317c6b24c8fa096323c0e14d2b9f9634ac20e8faea6ff35e473781a91c454c961d792bea3d71a2c99291eaa64f087c1118efea64b1a2c0c691da943b2ebc1468a1ca5d71a14aa741e583fa0f240f251d590165a8a7eec61b1fb946ae23691d52d91448e3469122a27b1a0c889510582ba4dfa486c14f01ba24326eac55123551d7e1b492c083cb02a431191051baa1d7c2eb96ce80a7012489e40079b1e1c84389873f03ce07940298006827b04dc09d813d1b6900160188004a5b3033ca2683d480171d0c3c3800aa4eb03641fe845c8e2b0f841cf842b28da0f2c3c587148b07037c322840508bd15ae0e78583080215aca3b9686a4df05442694df18d6a591a4eac29f06c61a0c4ea489986c6226262fc1a518bd35266a48e59034e37c2930c4690d4249ba91fc1d504193556086889b0346069c6aa52178a363a0a8e1c0d100ed3d8675e8f610a363d72117c04d045e01da8c2c4a10631015614e8054a2f33dc4afd8f74a28b185c30a861114453de68a28fcc9edf290421d8a208ac31a142b04dd79ede375c23e8f78a1f342fc96c8b4ca17f122c58d843f16293a3e7378e830c623a3a854d6110d550be634d82f88fc7163c49747b1876e1f8c3d88068a11715741f69328a0bb29ac14e8ac09fd711c48284fbd9c924a5c7724f6d816a02cc010806d04113cf623695069e3b1a3c19886ac9e2b0dfc3764343853e0d8c1a14ebb88264e9a415c52310561b3a6eec46b2a0d348e0ba8eb099b34f743e34cc3a982545a65cc02508f53196035833a95d70a7435c846d102f045440b8ac78eb64ba2175c2a506620baa4e2c209045a08bc35649b58d360d94150954529f220a47de46678d120a7c33349a980e648fa4d1cd131dae10747724991853e31924bdc3c31c09256e27c80f10215251e47182e7055208224a1c0e519b124de05c8ca6926700bc061870692533c543ff49218a960f247f5490586ce2baa2e5c5cf0b965972254c5510d1a19ea1bac4a906e923ceb0d837491df0dd437086e30f924baa474c935259e46d2471c2a505cd174e34d83750f921adc23584d70b9e174c36e96d910752326b4286e28acf1a2c2d486cd280a56d48bc86ab0806054c031437590820dd441988c92da643842b386e291935b542e1929886eb20cc1b092c110821dcc99786e32e3a1b8c1ba96848e175c7437145678c425a1442b8a24857b152416382bd0e16159a460cc6728c657c425848b5881e4ff48d1465984820d9430b828d0bf249843b888312d3a1964ba0488786ca221a455c2292b55081610285ad21f122661cd91850ed5224e1b6930f048e0a9c34a860b03e63aea443c5f90d9e21ee4188829106a422481495e88f231ae4ab7442391420d9c47b4421805e) (ReplayFast.packedGroup 6 0x17b496681f10dce068435f91d3070233fc69f830706663bec070825b0fe632b43db8715036a1c143888c4d1a564ab2680d1d3280d285601c85290a620684298801123a651d41a8940684c751d4a0341d5802251d401c853103aa474c109c6e7280d075601c85310a52068400880390a121bac1a8830d0a5214bc0ea868d2ac6025468294830d4619ac2989475187e1afc3f98d2b1a0234a404e87111a2e397402691d31a7e038481c82131a61075601c85290a62068401c85310c5a0754648942283ab1afc356801100721bac1a8935d1b8e4ebc284830d0a5e14a4abd94832be6163c1bb826303aa16346958f45051a2852755c15309a53aa605d80c11a0500e631680391c7b40b42314e1d9b22069c71e4dc9819a25926e3c4ef2aa100e60088039080e134ca3a86a9205a49bc8dc862d260635547b7828d283125968ae93832831095e35186bf26ba0d4c1bf93af010f54dc23d4039802200e46e686bf0c5a05f4480938f205a45240bf80870dce143c27883fb04ae259434786a7053249448ae8dc71d564e0c6e48ea092cb0fec27786ad12ca054c8528f4c810f45240088f1702fa05fc9c7890128ea1afc316912d2c161bac27784f102c6176c2f380cd187a427c1d7925129b6021c25386a71c3a069c6c54039a05a00e4759850e80733aa437380110d7e143c27784e509e200e433587f30022143c2728c6080734e3c48086bf07f600e435651f5a7d23b92754cdcd00221afc316912d2c161bac27784e509e2176c2f18c3d2a0624049c7902d22920a641d78f6718d23c449d2868f0d4e3aa469591f4a74b1ab433d8153274947d67b790bf1e523a847ca859110a22e821d5c6bf259a0f5401383ab02161a3c93143a7874e11ea7e7c6a729420b4c4a9847b066e00746984e7da9023162739ce7d034a3642723c14d2aae134c34784070d59387e34091f49bf337e470f828f072634747ad82771ce5387e70f8f129bf33b5c6898eb11cce391c13b4d61a2ba4e9c7e74d538c623e526a4cd611a9206946fc4d499aa6068c6a0425189a2133c35191ca8023004429882510a52066ca408d4903390046316938f205a0a6400852638d5a03bc169401184a24784316902d08c64e34008814d2902134c2038d4e80230944931862d205a118c9c6938f1d6603349fd86a300221ff29fdd02d271a09449318eb3019a18b423193fb0d4e49449d3909ca7f740b49c6862d08c64e3c0088d4ea2930ffc1e084d30d1a4522931c62d205a118c9c6850524c54fde93791eb080e4fb62828c6092cb1ab4a3f8964a64b0e3c7b1526398c21aa47be93831e89472e06b909f00be019a8ccc06700be0a628c5c6e70be53a0e6cd8e83035239224e3c9c71d11395e1c797389bfb4e9c9fd4d5981ae019a6a7d2511d1e068c9df89570c62395a697cd4f1d9d34a668d8d2f0c6234a26a7d1cb1cf5325e0d28d8a84a30ddc128440b97022c8c56c970d1719094620586bf029a064c64b8d4f290214c4284810b003e446c87d8d590dce098c1288c470be535660a6810b003e43ec62c4d4f8816064c64b814d0c5a34f69b784d2992f102c0a68c970806332a64bc40b192e14c41bb9481029a042c00f80b50ff90b560a6957b0782486401384a905aa042a64bc40b029a134c2038c6099071a3c16d86ac98c33f2c7a286311fb1229e4538d4f034a068c69e440b881614a42988e59081614a429785310d7e06640668d5928b637f473093b118c2325c0d28c829bfb133c29785310d7e18b46fe92630c6246648c552639bfa18b484e9199a86a4ec284ed1991d1d37f69288ca1276135660cc8d49819a1ff69f68d591aae069c6fe440ba05a4e3c316829908160634316845b205a3524059938f0ffa1afc9df945b276239869288e611d1d3526205818d0c5a116c287938f0ffa13848168361213a02cc6a4509d8c5a116c35f945b24924ec496a8f9b24a23a3c7b790bf1d420694120876b0ee242247aec28d298935266a4863127da41546ac86a9072639ca3fec62d0aa61544bb38c348023516c0a38dab0022101c61a440b9b9a3964306850f1b9a1ff420586a90d4636ac0cc80cd1a9239ae9f683931c51102e6e6862d08b649447478199019a102c730c1a51b35102e066850f0ffa35646d58f6f0c2e0d84336868f0d1a13e475082e11e52102c1b98549217e1aec84e4e1f808a341468d8f3b1e6239bc10c82769bff3f2cb918f6e9ab306940d18d469a9335246ac81a5034634da6accd59035237fa704c0d100cd249e4938eee9bf7387caad8e6a9ac338246b081a91cc135567ae8f4092af502c7374927924e3a2244dcdfb1aaa255c44d4c47988e321a2d8c5b100ed494682b8eb0a47f19e418c4f4d87f613c47a6522789ca14127b3c1690a1d3d4e84784fa9c7f010c71f412381d6048a77cca67089229b26e4cdc9058e0b0c77c4f4d82ce13bc992867a9d673acc272938d032d3ace9c681a09a7f010c69f4e5d9cba38543824dfb9aaa37ea736c3ff2431394ea9c830c839f073c9134df79bee394c3188e219c42068c7364dcda05a4e323f9c2630fe536ae0a38daa85cb0b9417496869b8f371c1c983911b993aae7598eaa9c03380476449478456251a132c25304ca17ca794d691177e5a4421d8b909b6b17742f582729b571afca43420d8626083264ac5df24a131562ed9652987f)))) (q (q (ReplayFast.packedGroup 6 0x9ca128c1c529020534008854309a6101c12841d58aee004437485e3038a1afc0ce85db241218b40ea814d080e1a8c16a84d312a6150c171826308bd07562bb80110dd2178c0e286bf033a179427b85db2a06520464187e912a6150c35384311cd607522bbc1c502de004437481c52902178c2f285e7029a1afc27b951527ee133c0e08fcf0b761a8c117895323ba342c91f96b288a3101c26941c58dae07142bb814700222194376812101ea03dca3480cd0c5a11449048c3d0d7e1ba425485e3276236ac33e868f0d161a9c9248f1506262854144819504ba45144b24a15a4a23a3c730909d0c6228524b2c8e712ca21f475f90b490fb2cbc1b18a9090cb07140c586d7838a21942bb81470022482435f862d0dda1ba4066812128d2098461e887d0bb6179c2f285e3004a03d49d484f70dae0d74a38825d0d1e1a9c47389651f9a31841b48f2c98c32cbc5dd8b732b322a424b2cf011e363d446ec83d91ce921962bb8147038a004435f862d0dd20484a3485db0bca178ca8184f727621fa4267886518c115de00889650c5a07142bb817f18be18b40e2896501ae4e4262fc4d101ae0a64130823704ad15de00889650aee18b43a24965838a2594201862d10c925960e280cd0aee1ff4128817d0d522592622cfcd26fa3d1a12bc6e9099e095c2f39425187f19bc18c835d2d6515de0e2818b02e24a2c4e341eb83d615da5ead02d01b2150a43ec4032dfd1b560c08dfc8757030c0628f40838b21f435480110dd2176c35f85e3038a2f5434783ab25ce5acc2f382a706ba023c45181db1b56482461e862d04e64dbcb7f87f523ea1ba42ed8f112412239c36a8c3f1c3a10746964c3f9a26107476b46d596da2b3450686d516dd2f5635483ff243257c416f935690fb00440e283ab25ce3ed4b59477788d631121d5c377038907fe2fc94cb2e81071600886ed075607148dd862d10fa114437485db0bce1fd4a3485e3241230f435f936f2606134c0c084ff04ea08c40ff81cf17aa3a740fa8f110d521dda5eac0110dd2179c0e2862d0bb60eac43e9209187a1bb4a349303030209d411881cf0d7e178c0ff91bb08a21fd478a88d30eef30fc3bb8d8319fe34fc7688ec31a2236f4161800504323a8a4a3c40f002907fe99b81fe90fb00441d581c50dd2179c2ed862d0e8a1fd606d829902e64dda3a2d36f26065bfc2a184d288a314d422d41c588a2071435487f5075651a40c091d312c911461d58011038a1fd4a3486a923a61ddca0c83931ddd071600883ab0dd2179c2ed81c5030209ca0ffc3ff2be21a3422886ac838b1fd400886ed075651a437485e70bb6482461e862d03420d44138887d099e07c42a1845f00da02dc06981cf0702394c178957b1e2207d40e28d3f28323bbc8078947044a2f543818745051a07fc7934bd5826604b46d7494787da0f9c7ce487d8c5a116c63047f580220eac37487b78bce176c66d43ab8022482461e86ed07561a3435386a32be21edc3fa8947099e065c31696ff06e6096c841838110fa35241898db71d02366243ec2d7062621f45ea4a15834a368a43ecd6b10fa33fc6828ef311ce39a450a821b0e02015c387878b1ce651bc66e8d2697ab34146df8d131d2e3a7a50ac1330272374a4a3c7b700221ba42f283ab0cda13ec345850503311fd600883ab0d161a8c37485e50cda13ec3f487b7033214d474792511a9e06944008da48fd318b422d93ec8f6f004437485e5241230f41d5866d0d1a57c434582e109f61a8c3169515251616ec06d8299271e08c429b800f06e634ac4738b73141a2c54a8d8a768b7754549fb853718c10eae00886e90bc60eac2dd8dab21060b5a2ddc3ab033216ec29a80110dd2178c3db86a91b56353a3dbc3ab033216ec29a80110dd2178c2f385db0d5a36ac3f48d55002248240f886e9187a179c2ed8271046a073c3db47e9a66e09c23dbce15187e37e22ddc62d120240b42dd936f2606019a2ddc0110c5a116c9c783ab0dda16ec354925105de37da2ddc3ab205a1ab420384d3028e02cc3fe43ab8c5a54546e685370382095c1d586a918c1114635492192be251fc82043ab8c5a00446e681c104ae14dc37484cf251654540a885e70bb6482461e86ad0b7634ac4738271123208d49ee42d798be3a32131c5771925095e26884cf233107567108eae80731afc37382d68023004401c81770022474c01c801102f218b40ea899f1b6a511464841d58022098c01c80ed029a05bc35f817b28ea18b43db85190a5e133c0ea86a905a61fa41d587f517aa47d443e8d3f19fe34ac12b81b508a2340c6b8903904364152228c1a71a121144721425799fe344c6b384511dbd075635f87b7099e142437380ed029a042c34781790d5a095caf98dc7061a182c33d948303aa09b44a3858d22ed095e34786ad04ae224c9e4885a8f6f03b47238f671b8e0b4a131c039002205bc1314715ae723b1216bc67b06a657ca0eac2d7046a4d6a070d2bf209d00e60ea86a70d5200e407080cd00221344267852f0a6251d431691cb04a3494482a94190c6247d20eac62d03aa00e40708531002205f412894751b91075600880390a5e03840be853128ea033426884cf03aa097406b9425238617b672b8e2883ab358492840e18072134400894750a6214bc29484cf03aa1aa43538a150a120c34a41957b1a02) (ReplayFast.packedGroup 6 0x17a425c8213097604742868cb6823b04742a98fe5219e481c42044b984260d844e58c23169a56dc5fd403986fa1e544ba83d906e600e21ecc50d21b100e626584cd00720f644ba836104b61924436803d133a12e44d08889131d25d63ca83d9042612ec4ba9631184a0d846a4497587b22d2a464caa924f6546a3cac373195a129446489751932060401c84cd09961a2c66d879492eb23241ec8039099a132c1b08649133a12e44ba8dab129932b601c8c6d195a012c0248017003205b416b4cad8996133401c864911930f64109837d17f62d341b095b718451e5663687fc890b367c0d28e8687b30dcc1ec84850072133486c912b094a189c841960509960a5414b8efb0ff912161be83d90f2a272a1ecc3d90072133426588c918da0a543248d3b070e012c4018c5909ca1212464cc6d052a0a5c3248d3b070e3bec0258c588c930a5414b807687b30df41b0821300720a2432484bb07b2084c25d8d3e8c9330e45b081b92d5643a21ecd2c12e3232b201cc37311920f6486c84a5093a44243139605099a181c324864d0d4616fc9e2803900a61ff21ecc3d91192084c5a68d111786353cb568bfa9a9f11aca838a409a230f645a5c213169a0d8461195b716962fea1ecc37306fa0f645a5c8c90f2b1434b1b8cb687b3232435f83610976272c31390d9093a181c32683d9086a34421ecc3d9291219242c793af05361ddc5dd8c050f2a2e321ecd48909760f624e5c21306c20ddc25d919116c2303c55c829f0eed23ce3008439105523264798b4b234e0dcc47988c908e21b045a583611a9e272c6be90e110761bdc8f28b1b120a0ddc53e4d7d96522dac300886b1441272e5ca8b4f178a290c206861f048202a46be8c1f0a96433c9a3883b0bfe402460c89cb2d3935f63a68e0503ee0f0c14396a10865353e4648361184e2f1c5cb8b510d02180421486c91052595452249cb853612a2464c4bb1a9e06e46be89cb0f9e3fc44644d7d837236d26a7c361097606e48128d4e9ac3177c2f2864c9a9f12ec5d48bd70872147c3ea88f924aa2952242c38709092ece41c8fef1076432a479c3731a9e2d2c1be836111e635f45d98b3d17fa1a0430f8d609afb0d8425d8d7d08223fbc5a7959f230123ce25d88f31b5a06e45dd8db58a421bec9704dad837248ac87048f3897606e48c6911711e62c8a6a7c37d06c212ec6a78dad184e2d44adb8bfe9b5b2ef425d919109765cba6a7c3611a9e309c5a88bff1b57373c2e487ea9a9f353c8c691a91825368e34d93449b0716cc8204d7d86c211ac5e28681258220bc3d6848107623f7c5b583b7177d35868ff86cb0cbe20a4814969d146135563b685fd22be20c26a9c33700ed353e5a38b652eba0d3a494c32112512d2e1b98b4a9a9335246118b93178643343a8c75121c135260dc85210f9e1bec7f892e125a52d2e10984bb06fa2d2c69f4d45837220aa5a5c36116962d346118b93178659b43408601081a487c9a44b4b86c22d2c0dc96ab0f9e148269fcd3f18712d2e5a58b609a7f1a04612922316c532b65a681b9195934f6b9f84d69a530a8414f8a5c9a4f17f46e74d119c0e4b02656d02516992d2e1b092c110661bec590900516590f665a58b4484270f64109825b195a33ac66f83b10aa2154c31684cb22ee26bc794421386fa084a685d7471cf1336e0248e088427084c1ec8c6d19b612942868cff237605a41c3940699ff420c3fe4cdb842632dc2f296051f260dcc1c3421387b2336c2528212890b12146c342138a0a31b428986bf21060dcc44d830d012a084c3f94cdb8a0a3f5a65bc4712c5132d62fc90e6995b18b41ec840308c930d67758e4d034e367a2ddc5f92996318a2d5d1bb0f3d121671981a722610f662d583d9293230d21ecc5bb030218b42dd85ab283e101c65b822f0aa2178c24286a90326331c65a8caf190e0f6463a45ab8b7606342d546bd9b1638dc0d48e7a8b5716ec0c08cdb0d4616ac2dd84a509421aa42668d0b0a0a1af46568cfe9a17012c360958b1a1241fa2d5c37d19b61aa42dd81c512ae16ac35185052b1614341a683868eef05743bb4cdb8b760634316845b0b76060466d4d09ac9a4da23bfc28d0efd33fe2d58f4699b7353c2528c44995b4ea46a24c838c264872630cd7d1d85094692282508e5704cc3954c5f861239922b3c6050acd30fe34e955297ab04ac93b4a15826636b24b2c4c927e9254e0a1912a84533e5c86141cf8452073a0f6c36f03d9018e20180628afb186c2be45978d06165a432c68f26851fd66d08eef034a3a223f4ca050b222d5a3a2cea71c36069c6b846d79e72354c7c545bba93237fa2bdc3871f2515de0238e3e8a8716ac79c42d59caa3a340d48da484c702ec0638d7484af547c1c44251a796084415482e683ab0d4c1c241c58af63bc2008c0110c5a07140a6948103aa09440bb8c5f1a79094600881d5038a520431682510dd2178c35f81930bce176c13a825729424e6a12bc6e90462073c9b785e30d7e064c0bd85e7241230fc4a995490d5909463168011038a07543a294810dd2178c2f285e70bb6053435f80db030a1fd489584f71f9e095a0eac1c503aa064435f81c500221ba42f181d5031e060c06685e50c5a05dc5ea825109ee38f47e78dfc83ab004437485e70bb607140ea819304e507560e281d500221ba42f385db02f2)) (q (ReplayFast.packedGroup 6 0x14c33580090d5a314c16c85dd0da6000c2a985570aaa0ba4266814d0a0a5bc463484a685d33134029866b00121ab411c8003080e324416c85dd0da6178c4368d59116205ec8408c4680a7313433580090d5a000c2038c9109a21922004ccf700120b64338400985b2313433b8009209e09740d0867505b2177433580030da6313433b8009209e097402984b91d55014e16c8061116100262a88c4d18de0b6400182370d52054c4cf80d7214a2fac639840300a600ec650800918ea119431682e898eb14bc3cf4c73989a0b64637899f00061aa42f185dd0c8e313411b909e935f100c29a84648aa3313400182d90d5231bc2ee86771fce177433586d319be0ec42a88ccf18ea32bc4d7914b058e2ac225cc50505b222c425c8196989b0b6465f8ca09163155c2aa850518d2065a174ccdf006a32ac6398d0f19e50b6667b819305b100e6264803885b319ac16c82e9189a314c35642e985d219ac16c86ac85d30b6400182e9030222c2174c5e30aa217742a982e9046a1934bb348b185b2000c62685530aaa19d401c96f1094f129c66f8ca119d632bc63a8c87198e087c458945e989b508c16cc18100060b6429a840300723aaa16cc0030d520b642a985550cea00e4b788beb032a33246708ca319be00d46508ceb18ea321c626813304ed19d6001852919f1000e0018c80894f338465840039386511400181791f39000e33a8003033a270c16d8675094d000e33a89c31936321404f800318f519d64e181930ce3064475b44a7a1023a4a16cccdf076219d433885510cd608cc16c84a6997f32fc1c88cce9f4b12bc0924f9f84ba065a7cec177133d3adea22899e9d370e2491449c399be0ec44e14e939936321463dc1a318f51e9621587a49ccb3e2c28d8f8e8c8318ec3204e5b8d82417a704ce091cb537ce361835523150c5e73283168c87190c7424d4b9be6069c6a54e91a92e4d4a706c21b1e31235e0958db8840f081c46b4def9bde3ce2654cddb096908461088208864f17848c74211864e08421f5c3e507d63e7246bc5851951192e46b864b042128562598da90cf24a02098ca150261382e7488e9b042a3a4a135c25904d617ca6d4c66d09651cae51a828d181104c67058e0d026236a21f6c72b1f4a3f141f68f9e9b73039463b472b87de3ea209ec72b027a3adc09a81391b713ea61f483f11f5140e62d885889f4b0fac1f98fa4a0570894aed5025899a132c03b500f8b4e3c427f2c69b22c240d22d8c5af0b613f3eb1685191d424a7a632c06d18c939ce14e83211ce53ee6b6f90db10353cce2248f328e471a743914f339e66148a3bcd0a70b8e47522cec59d16ce11245d7459d887e4c622b3c6250acd077602b87010ef21bcc0ee859c9ef3530cb4e4f67887258d27aec60b20811e961f187a49eab163c3564f4d8c065bd2230c46d08c13cb63d691009e0b41345594ef38a960a740fe832129e533be3508cee9db7464c21a94049da31db45ce4e77879220c473b882e9d9313f464c4ec38d1e29ea75fc54920553aceb6295e49d5f1a648e74e9f8d1e3a7a751c2411eb93a7e69d86ae9d2f05149d54e479a621aaa46ec1f726c91d0635d829f0d124cc221bc6810c021b2441787ad10621e4c8bd8469081a0edc48b91932546120421384370442078425f874111b9298e2d38e4714c53a361d88e8c9d1f40a4ae696549d1b163c78b4e8783e65b824c8c469132135562a48d549d030ea404a4e77a23a44a473b4e799016558273bd5cb214539ce35081fd223e428a735c3212a15399e41e883b2a5a3fd2732d555063921ce2fd88729cc311a471f457d879215f272ec29f2341395e3f195689c9b043424d4df18d0637c2723d20f1e2d38fe34496029c7b1a8415088189c6b50b43714d0f8266343a719c5fd2a3538c6aa283212701223e020888e9c43177c2f286469c3b19b43564e15a1b24e2a706ca151c1636e2704c21904463c4a6e3cea90172359a6dfc02f19e333c43804cd5a57613e207dc0fb1b8d1cbe6df8ec88c87485c73345b79ef23bc20afc72f02bd16d62db85b500ed18f666a8e8c815b190c31e80ac99ab3d1c6968ded1efe3d94073930919a937fe06e904a9bf317e493d4df78d4a19ea6e9c4bd15310c3e07a830f024d37269358f389b7f39dc0d18e309b7b3dfc1c88f469a7306940d18d389b13362471a81a71d9936de87c962d06ce58fa694cd2920b936d635986af0d1a4f7a6d6c5fd2bf107ae30581ea80eb0f041df807528a936ae1f983e71f7135f67e98e5109223efa6a9c46d0822500a671cce32da50206040807f0ff1353e34793d088c3184c23084dc9a93383476d84911dcd264635d89909a7f14547eb4d3b8672354a68cc66d0d55344671c86aa9a1f08848454ce9848a00aa656d30311a530966338d2a96971044887964a93971f2426e45118a223f5a4c7c3851f2525d65978439164522266ef8f55058a3c12401c6272a9517a67e08fdb0af23c9a2d6ce9d061a03cca1843fb8c4a16b42c3411d823a3ab40618d0e823b031c0608d18807304746748038823b047426580390bd2133440183d9196e129444483fb00b6117447e48898bc61774335818d03025cac2df8c4710db336c029864c9007141467b80388f2b433c9978a04823b0dcc08e44b989ca200a08ec03919be1544109811d182e0edc5c9411d8072) (q (ReplayFast.packedGroup 6 0x8bc6098c0f171a17ec30984d9107e20f441d88f90fee1d7415e87e30cba151421a96950b1e460c347868d1b5257ec84092008fc72d146098bdf0d32398455292b706ee2bdc1c282a12a4e3b3c9658f6a857b140c27f834b045e303c60984d9107e1fdc47c8b8d0bf6184c15e865d0a8a10d473986368cbb12342fd8983130214642958bbb087643b4ac080a51dca3f1c0da902a857b20f43d6883f0fee304c60785fb0c263fdc5ef84690d32197495b8aa5147239cc34495610b1e1acc355831f0d1a327c15e8c048cbb2f7c41e875d15ee549c97e8aa5150643241c48e3689b343845dd422f869613fc11790dd045e0d2c27f851909b21f8cb6d90af219e438432e86532ce220c441787f70f5a568c5b48949143e42cca64844d0b1e5724544950b044e0ca4aed95ef2951136626c87e3907619de37b96ee89b3545c8708adc845f13fc1a5822f182213fc5a38887147508be27f834b171e479441887f7182208bc95b8a3b154e1f8ca64422f89fe0d2c5c791e5105e1d7460884d90a8a19dcb53822f142919de27f8af917c24bf45538a83219237da26cc4ff171e479441887f711f21e4c4c489870a3214ac28b848d0cee2ef47728fc70c2a36ec87680a5036a399a02ac29d1cae015215ec3b7057a12221a5c50309b20d2c5f58b2b08d6267cb0e8b6097d742c4235961d2e0e2c82595d61f16450d2e26c850306962cac5d48b652b324adc55e4b2ba4662e9c59285f918ad00560ae8681053e0d9c36480151052175c955434b89b2140c1a58ba915b64a14592434b89b2140c9198c3916262d94acc8abd0d1e0574af387cb22420d2c2e8823d249a0d843e387f70bf64f344748c3089b3140c7bc84d9055a2cac5f58a1908d64b1441d90c525e52fae5f58a171f371884b6a4beba5da32d2595c5032466267c17e8a510a8a10d413e8bd2933f184c59544d99ef2140c5f58f9b15b22e943ff846b133e20ec54190c502ae13627cdcae30d365c1c0484beb9ef2140c23590430f92210491996d317d602427bcc50308d63de45d48ba714361a04b388617106220a441a90890fee43943c08283250d3de62819233187229546598bd6897f244c357413f926a30c2088c103065206d408884bf027d28561b986c3142a557433789c1197d3b368ba8caa8fc71f8ca85499f88d6184cb838ad9133e2a1275bc43504f93aae30c91ce9d4b0d8c33345558d120a742358555239d3a5e0ed904c9d27090495c86630f213a4606f8e149ce728e41468c0e8ce72f4c1468a26861f19cc9fc8125061e1acc254941c9ccf0a3cae147d98fb2428272dc69d0af9380e1238c889bef539c3cf422fa9ce449c3cf4155863205541174df382ba4112001c0031cb5371e0018df29abb000c9ce4641800619026a7c0031d21127e001849e84d7000c1354d0f80063a5a685c0031bed34260019484815b000c056426580060992680c0031a9d16b600185ac99f3000ca4347f380061fca67bc00324c533ce0018e0298bf000c62f4ceb80063faa2b5c0030ad515ce001857299c3000c9dd4cdf800635722cfc0030b3d244e001891299ab000c9aa4ccf80064142304c0030c113326001974a998f000cac54cbf800641fa658c0032be532be00194d69957000c7d34ca3800651f2044c0030111328600194789937000c9ae42df80060b7a648c00328fd0b4e00182d29913000ca064c8780064ea2642c0031f35320600192d098f7000c9da4c7580064eba077c00301dd31ce001905a98df000c8364c6b80063a922f9c0030be519ee001867a98a70f0cb3d4283a9920a342c782830d660c7c1ce4c4da1923402623c3c925212faea8b8da317a52bae44a81fd0b1e24bc17c43cd873e0f324e1c6130c3230ca4cfc69b053a399c81a48b9881a36ec21d878d0f2e10ba458c5e10bce191a3dcc127024a007c03580ae8f571d7497e45e39a1257722c9c0030c0e3a9489d85e30052008420b42b788da5cca0fdc0030d7e0ada002c1150d420edc20686010d6a1a04234861b079249842a987b90f6a07ec8bd879311f21eac92d90a1084e029489f922f0b2604dc002479590523fc48148794914b000c57286091521225eb67883091230a9418c488d97022b645b98a19174239cc542486d9632221c50846f1964e221c50f46d38c5221ca338c671249e28ba33bd5c5171d19d652e81fd154119c65c0843b176119ae6858ecc8c9719bc35745eb80061a944894211a0f208422f1d0790c9517763108f788b9b335487745578cf23422181c3030aad025e04b8dc686970a841a54551825e154225cc61721210e9626584b88117022c1d241ed8d1e07b215ec68705790bd635082f484ef00c413b45cb8d422baa2abc22b0de115562e685ca8aa71a74aa6431ba25a0c6a2a8c2191f8512e66d490a885d3050c9e142d981d652b2029c0df080644e2001ccf700a6000c17481510a6e44ac16c44a7876e2ac2174ccf70006061c4e142d98bba000c2f5818b04e5014e67b818d000500261b188b8800733dc16c80090cee000c83380530092012c0bd8c468007014c00180192aae3134637800900a60b64635889105d222944468c4d0cd600243568c53087233aa174c053000622442a988af009e1324888889680a7313433580090d5a000c2038c9105b20ba40298cf685d319dc83382e7029a3222029cc4d18de) (ReplayFast.packedGroup 6 0xce4a1c8d10800b00140f2810121b214ac24b969f09fe140c2aa859315da2b945868c4713ed164e23586b9111a410c3e291290dbe1a242c946df95222a649308ab68b271d7494492fd17dd155657b8bdf154a2eec60592fd0f7a49820eec36914ad00160f281012d3e13fc86c87cd0a561a04884800503ba15545668a5715aa0da469345558c4e339c1c083690b26276c52d8a59188e29820eec0052212189c0ee83810b26083e10783a114ee29e44ef8c4715010e8614e83691c3d083e350869f16f9077691980058c4e00145688a5d15e20da448b81d18b1e01563038646800b1ad40028a7b170e2ddc1b4829d0a921db43509662800b442431383810b261ad40e8869f000a01542348a2917b207f41b4876d00cb01948ca4005952a22745448005153d015634f854b0d6a0a7402a872d143e28cc2068607048e0dcc7a541d195422f6c60086a108d24bf492d875a8203083c347850303a204045d484ff1826079463e8c3703ba579c795971f16c9077628184ff182611ac5898ff703ba56fc5b2420f8a0607440808abd0a06074408084ff18260794107834f17ad083e28184ff18261a242358b131fee1f1c3e288f9251230dc70283c317ae59ec52a41dd8f8a0a84932868529ea30c2094c5490d0e172a080c1d103ca18b427f8503041e236c57b88df15b211ac20790430f8e1f143e487930f5a21048678b0d0b5238143a686b30786504c11690210d1e0cec5838a65025217fc1db8c8b126a2d6c8da910125fe107c1d0807f07e6077c08080c503b9083e28181d10d360794107846b268a15543478c7d0dbd1bc68e785d10c3230a44de8c8a8dbf2dcc7558bd08aab11ac34d934516e61554548420f83ca074427f8503171a1b7c552868f18fa302c107836f150605ec7da88a3066e0ce40ed91630a8a1bc4867973518091b7e28184ff03ca074434d8a390dc20a7434d883f107a44743ae919515d607dc3a68c0a841f302c1c18a39041e495a338c36914f5102e30085fd170d0b9e7c68f8508fa377a0e8c1e509fe0744205860705ce1a04384884f0a56115c33886de909f1a04a0286df936a2b4457986010dbd1c2658c8ac115ae27fa173cb8f15f22d1c1738a3a8de3212c28b440b83a20794205898e8ce3456463e85a91c0a1d34359822d0412167c0148da907a9102e27f852b081611ac28b8671164a286ca838b748ce3212c3039405081e410c67386710f8e0d842c786470bce3d2c1b28b588ce3410c49a87c71856292cb408b08881711ac858840a83a307440f2465da2b2357c26c81450d66219ca878d5c83a30e2481081d0892f181ca02440b9f3627bc6d18a0c83a3181c12383732bbe4b7432581d102fe09d2187c36921a10b9e300868106ca0904a9742bd8a961c22141c1e905cd08be34685a70c16125a0f2c4ff0a0608bc14181e5181e2e3415e9279168a2eec51c80a91ce63a8c37e881321d90af628184ff171a303c15e8bdf1472185c57b8bbb081a10ec05488b9085e0edc3cd8c05225215d49308c0a83cb0a0c11781e5061e13fc5c5860124f22d0c51b951b256e2a8a187d27909fe1bc443692b70d02185421d830f109e0d9485b89e51466197474a430f909e27fa0f2c283045e079404884ff057a2f746258b4305fa28dc0488bdd022a1afc90486ed1812083c187927c83cb08bc14182bd09fe1a044c4840b0ce2079421d96b307021a3c29586af27f23134397498996ee2b4450881150d42185c1469671216a20bc2c7875d0d564ba476146718d02102c42789f11452045435091e5216e20bc51988930eba4ba44f2440b8d022b745d58a1f022a1a8430b828d23ca42d4417858f0eba1aac974868f1511079620586151a521a042fc86b5081a19c4120951b14ba2a540f284690d422a849f285750a922a7a338c0a90c2a2b0459981e5140a22e42ba95e2881727c451489e513fe0d9cadc4283845e0a0c20586710a0611ac93c8b6117a6541c5284671881611ac28192790ce2261e5918b732a0e2862338c40b24f2140c95b90430f9644843388cb3141256644f64671944e21f496d8b2e8817140c2058ba5012219c415e8bf08ce3045482187c522522f4c9308c3324120bec17e970d16c1102e15e84ff0a0611ac3388ad917022dcc3508115069e1f143ae912905f64bf4930849b08162a145d083c31956503ca9b8cb88ce319c44fb8cb315c919c682187c711f2261c3388bb0930f410c3e291290eba1f1c88e846b0d42045497e849b130e32cc548868f0d5623a42c78bcb112a15d45e8498793da5b0c347857511d2292241cc36f1f690a0e1178283102b142c90485452d4e205426c4283850611ac41c927924662c845b89507142d25261b2836914e1221e5f48893152d20e6048868124662dc45bf834f2e1a1f14590912905fa49849048b9e8cb31f1417d915485070a0c93c8659102b142c2a292092ebe45c418486af0d66219c3468c9320e11f8e41490e5069e40ec58a4659a56e48cc9e085f90fc6373c3148b150cb22832141c2bd24661a0423585f92ce220e48a888290e921df44048a0d16ce439430b82828fc71a0423591452ce220c4414883521121fdc8728781069e28345b38283850650ea32ec58f1215136640a83f7298e44d46af434ba4da40bc50242bd8a1648242a291712d4e047c40a8027298d08be28184ff0696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c2278b8122b64c3c5bb81572179113e1bc8b83037a2c5c50792c51076431448f86d90ec62dda0dec1bd0ff50c8e362832286f30de4507439d96f20e745c0844f17060c8c53c836925e22b3c345c321234a1df437b92c0889f0e741918a79073a2e041b48b7906e6091c0dc8929159e0ab41ae963d141e055c5bb87d725890e7653c895d0d160d8c14f877710ed0de61bc839d089e2e021cecb7906f206e4884878907022b3c48f87cd16f643641ce8a7906d2408c86f876c873b456c287437996f22dfc1bc8b81110e29e41ce877e910f2dfc146836926d620d43c095f486f347ac1bc444fa212113c3c4c02d037a2c5a1bcc379037a2c5c0dc837f1d9d1dfe5bc86c506461dfc8d7439d8d1e2e042fc828d0366004435786ab16ce0c7c2c7959b26c60e723bfd15b0a090de65bf8011123e47ac1bc800516f206e4767844fa5520e021bcd5032026176c8e086ea837b0cf41918a0f037a2dfc42b85670efe0d845be8b830d2e0de44378a78837b1a2c14681bd1706004495b86af14f20c7ca8241bd851a1a2c0de8b79110e17d483241bd85e21a2c48e891b11de06f42e3878916ee11ac69e41bd851a185c120934d073606f41cb81392232201cab08637044e113c38385dd0ece0a7c19548ef84820d8c53c82a5066258ccaeb8b7716f623bc2a485f7107e38ec5b348878d16221c1b091da910f185c120934d22320e5c403831f1eaa55823bfc85706c2326426f91eb16f2060444381b927ae2dda191cb17141e2e041b283230efe2dec2fe89890eda21ac41a8b830f02137c1cd81b916f1262650785fd05120a345bf89892a3629e24c4c3310d1e17f41b2876d10d620a45c190290d7e137c88495930d5e3c744018157080e31eca6995150ff91dfe5c08323162e0d94507891f0d1a26243bf828d16fe12b43e68a79170621bc34b8e2d16f91dfe4c483650efe0c7c198950514f126261b2858f0b6648b45bf477f8d1a0904358877f170621ac2fc84ad16fe26249638a78931318843b891212112210c867828118fe2df23bfc91f0f9a00445bf4323962e0d945078241123a247c48d8acf0542426c3b89121205242243fb88430ef626245bd90d517061f345bf828d0c2e17e49ea877f2dae3a8ca648637064604e405d94a893132b3c5079531162d25769548b16910f283c48f84df16f2221c3e68b7b037225748d38b8092bb17f4a8d8a79256e3c741bb840724de3b12443cb79141e2d9c22d859d015221466cd928b23a620049df44df941e137c90d85090da22dfc78a8b8100222c5c42892b714f1137e5078b6701520bc448d8b7708de2c5c96a837f23a6362a237c4110c4602a496d824102ba2574b9b87710ee6137c063908911f21cdc23782872cf6493c0d8821707c604b463b47fb959e26d45c0868b0ff629e42e988768ff726d45c0868b0ff621de3c48b768ff726d45c0837910ae2dfca8b883b218a1d8e1a78b668b5707a476642ff84821a740fe82fe8af7055c71a4455822a392c72290c910023ba474281a51b390a0e154828284e70a7c341836721ae52c211ac6490c0e091c1b9953304e608d4a19434b8c2a1fea158c83d0ffd09c61248ce8839f14a40f241c5838a27bc0f28529039e09c415683731de23dfc6de838f1eca3e4c91d833305de16aa138c2ad10ee05ec91d41cf838a27bc0f285190a5214d426484cf09a2073c2bd8011069606040ca8011056209c4731908304b63f044738ef11f9a3d9422a8f0a84e31ba42f385db0dda1afc35486a706663244177921905ae3c4484180b504e20084a13434b92923dfa0e7c34b0326520495893bd039e1afc1c3434b86ee4b9a0e7c331054a1a3c4c48cf9070e0c640e786e8838b13fc4f781e509920d2c008852924921d8c47590f717c22e0cb7981c48ec71d8c56d923315f11d8e3409671038a20a40ab8ff1196a292a1a5c34b13de079427f84c90a5212ec92480910ec6482493686b50d0243dc5ee8b7f145a2fb42358ef3236a221a3b1d0f717ba4be45f9434b89fe27bc0f284c90a52263c904801101221d8c936902f0696281c59b8c4716591d8e5a18bdd177230243b18a36931f27bc0f28529131d292eb6d8ae6942b18042fe8b9893df1e542d489ef092e283629a845908ae240c35949ef8f2a001429a8496862b19bc18a49898d1e33e49de47958f2a134426786490f2a14d432786a90a52398a45cc3c9235522761c285428f2b001427f86810f2a5a7c86c852b005a189c81092b710da22741b2836914d5227620586070c8e163c3648831223a227448b8a9f167e546c519489d96d22e244118b7690db181c36f93c1229643fc49a46df99ce1b7c2e485fd0fd62c723cac7950009219e1238373247605fcb244795a56e408434088670f2a0ab4436860706e648ec7f3815703b64a1c3e48833111a0da46738ed0911b3c14543486d855a4bea3cac795194a339c5438b2514362e7414f966a8f2b21b43ca86ca90db48cc9e04867a56e408434084ff0f7a0ab4303837324763f9c0bd81db00ea213e42783692c25213e53d9341153d1ef63de8b8f154e2d1c51d86012a351ef63de83652e321b2a3deca6b140a2cfc396c36919f900160f28101000a14ac86c47099226501a36fc68119ce1f8c36445b5a1564fe483345938c0e31aa2aac6030b6a191a002c10103ca001434786270d5e) (ReplayFast.packedGroup 6 0x456408c813f2d12193cbb0845708b2240c00289b520d60fec1c480b3280d0fee0a2859f1f4a47c41fd86f107120d7a09fc119099202248c1866d215a1accbb19159046e04fc0a2859f0616458c3a6854709fe1e545c68ba116e60f4e2358ae2827f02248c1866d099212d49998119215a1acc8ac879b0e9a59fc1e9813f20c6125c22c80ad12065b446448e8118b104fe04491830cda132425a83c3266642b433786b32ec645643ec8547038a04fa3ecce03048e3a0420b835f004253c23cdc089230619b426484b526660464347867d2ec6212c8ac86f10f36543c701479b8112460c33684c9096a0f0c99990ad2ec6151c3ca813f971a2dcc9488a188233132404491830cda42b435997631096456409f80db0cda1a3c0a788d3046e06cc33e866f2d3e458c03b8e212cfe5c9c37882470e5a54342b9815702e605bc0b884b5023241f43038c6b04ea183c0ed96d5109d1cb61af817327d51bc63788ef5171a2e845428b2308d61a5c30c91e88de34f043788b8908164342378c7e30d9504fe26480890d66053c327976108ae1164299906112521d3409f430f89920224359814f2d3e2504187874d2cfe08b440691630c9d0c3e044969f1282132435986f1164a0c3c04497632d3e2ea48c1868f150e25041b4884b173a1324359880d08ae3884b938a1b16ea35545c746f181125d8cb4f8ba923061a3c543836910962e742fe95a7171e19766e78b74861f193cbb0845708b214cc09fc9030cb902262d485bd0fb2022208ccba917422dcc50c8697296902260448119027e121c5c6413f8b7e24c42de93dd011204644258b870d0a5a7c5c785a91712132420589ef0fba3a7c1878a7a8233121c08c411b9206046c6544119823202242d4846b0de204fc5718ba0827f04642df89310b7a4f7409f46f1823216fc49885bd27ba02245b9813f93de16fc49885bd27ba02242d4884b09921f742a38e9f086a04fc53b8b7316de1cb45b6413f88223fbc5d086970dca02a450c4119811224c42de85bf10965a7c2648b9d090e2ea42fe93dd13de1f745ba8e9f1b9e0da45434089890e16fc49885bd27ba5a7c04485a90f2a203c3cd81f10b1e212c316813f0232096634b86f0823324d461440898b7e24c42de93dd101e5a7c2649159129e1f742a380771d3e096404485eb2102046408d864b2bbe590a044c6390c7e19142df85bd00ee456444e824718d659244d28088913b16f42d4889d0492091457a9175070e25e244ec63f0c8a16a48ac8d5d04de543c88d898f273632a212cc6390c7e16f474f85bf00ee16a48ac837304b23574a87889d134a2594044c089082d227632291590bd6046c44e42598492091457a825922ea0e1c4bc90810b5a06624bcc4b507ae0c3462c49659952269483480950331253e26485bd0b7e16a493f85412282357a407c5bd0b521f664b2910b2e4d1e6e2de89310b7e4f7449885a90b1e212cb4f84c90f36151c3ca850312f11e6e4a789310b7a16a42c7884b2d3e13248ac843508b214ac64c8ff7159e2b5c65483c32216357411e879b181a304c6038bbd0c36180475f479b8f362ed43ec8bb68f37103430f842d0f36449485385d9101e300256bc3c120d25862567c9310b7e458c0a0894f0a56212c2de83c1099258624a7c9310b7a16fc264894f1b524f742a289b50236458a4a7c5bd126216fc26491590d5e2b3c23993dd126216fc2d484c90a8a26d48b194c7129d2b3e264867b096605141828cbe92f3304c6028ad7181524c6425858f0992265cb4f8acf0096013c25a84670b5225e448c893112462b8e34b934492f31324b4f884b0b1e265c567804b009e12d423385a912f21e743e387c922f6210486790a1134d25e64bc897d15af5c848674acf9282262c49a89b29583218443f888310d23fb442e4a9f80961ff2540cd01054a461253cc03923c129c628589b48aff18740fe857e94c335c41798d4694b7179427186e8949704546a34a0f990e425a3e1d25d08221f0c3a449c1899200424dac0050a81263eb2184f1033526264c48c8f01b630ba4c4d06f0a6645b4323495d938233e243dc36510f65d02494c04b1fe5247e41787ad10621e4c8bd846b0c021a041db92a3214244048a792ff090208841f89576923b4adc48dc49d002123be78e92e7256e16f49db42eb829a22ac175437d86fa215a443c241207a411c8d848778cfe5d023fdc36518c51dfe1a7909323251b662fd958089bf0a7c1b18613064255146618fe50ef6561a12bc25706b50dd60ab8374837b06f419196f717010c8e19186d9170606f448f84df16fe189c90d87cd16ce2ddc5bd85fd0c0e31ac3bf8a790faf0da46e7477f9fd232aa26fc6d9170606f43bf8a7906d2137c5678e6b141d1dfe5b385f9037a247c9d0915116ed1b663bf8b7f0ff62c5c3eb8c830ca61a0c36c47fb8efe2dfc1b287fb0ca6320a3fdc77f16fe184c2fc868124411b6636c8a788eff0c8c3bf8b7b0fae1db44148ff121c22d9a3ebc91f037a0d849888b771f36283a3bfc77f0d860ab43c4cfdf095239b4810477f959e1dfc4da8b168eff2b3c3bf8a790d361b623bfc68306d2548c3654763aa1249ca36cc1bd123e4e845718b768a7f079429f45b5824e03d42da444f86ce5aac4828829107640321cec36506f35aac41492c0837b0de45c1839d141e4b1441d90c5037a)) (q (ReplayFast.packedGroup 6 0x4e407b949c86b3030405d8d1b019a35e207bc20f01ee3cc47048227264e3d242b486ae81ef021425580f7198247bc64683051e26086c6858f48828b3304090d0ab01633404840408581ee06cca40812100e602147a0814529ce033405894d2828b03dc090814506b1021679c820f1e860fbc06480f702420514a408dcb006201ac093813906263c4c70480450e0a1c4404283599af2069473781b306471b547a24085815e02140468d1b194e39ba07bc0f31cde06946bc80eb01ee03d400f8027041e3304057806f2d9a12a41de420f9e8e51d4a2d8e6f003e069405a8d788273330409d8139025a04cc7a18f311c46372c85580eb29020c1433484a10cf507769ff93fd27fe3af2081c09f267d022615a81612475019604080650112040c08c81dd150e2a6c559840f11aa339c3e3860706c232941238f4a83bb04642358627005a1b7c9e0879d0f8e1e4c4368435229e0edc8a541038112019404082bf02060774107430f88b250e2107cce714ee349c53f41dda46629dc4ef81dd252225ec10742bfa4662a1a142c06129b9046630185b31fbe1a348108d832af623fc00e85651a61022603280892466046212cd0430f8a1eb45ad82c722010466081868101020c8c1b486df005a04646e78acd027f1a841d041198b8a17f42e58ad48207436431390210a5e3d32044c065011202040818323164a04647ef83a316ea38145d183c92522286a08cc369064611ac3408b9d0a921db42e5882915b6439415692f2820701941b48ce681130a7c9254065810202240328103037a2a5459986012a3628a2081c10314d62a2453d83650c0243344148e8f13c9040e1b48103219a20c4417879311f2046447a8b2713fe1f34206862301522cfc219891707860f242c794ae8233180423486810d6a0a7ca8d874b10d2287c51a87cd0c0e3b6c09f410392462c6450887cd0816546a080c6a1102d0196016868101020194702857507860404234810313ca2a2452e8a7b081a188c05486a1022a10cc4e6849a8207102c1b486c9106220bc47c875d25fa2b444f892fd15ba10343119282820306f454a8bab14522f641b4840d0c4602a444b876c80cb1a0408081bd17b62a545148ae70c020da434f81fd00ca1b22080c4690202279433a8a891542297431183c9022a154a080c36902021eac41790cd0eda248c3e68b8682032b4456e8af313e2433420683c90c3602a444b40898d021ad4040915917c25abc5c78aa70c020da43648831105e20a48bd87ad205202245a38101181a1d2c14d8789180e0edc15f92a282031a045c786010d9220bc3d6898b154e1ad43128e050e9a448c633907b180e0edc677922f09122be425d80ff0c0e0dcc1568fe705090226a338a3a81034564264969f10960224bb191830d6619b4337867d0d1e0464040810104b236a446081032102193c710853d046e0bbcb938175031a0d641738ca51bad0966856969f0a0e14b4299864f101a59fc12c82e7194a339c3de42e798262af4acc8b6484b3053c46990ad101a08dc123872d0ae6543418384b502ae05bc1a8816102ca319c1e7802b03b2076c468828504b20da4553425986d22232080c4c90112460c33690ad01021acc0a781190d1e19f4337884b2d3e456408082590a0e14b4299864f046e2034469967f05ce091c39685732a1a12d40b88c2485cf48cc3de42598112460c2648da90d1e1acc081864f046e0bbc840884b11820b9a09fc9e9146600545014103899202243598081029e460c33690ad08ae116448190610e9a1362080c08923061a3c264884b2ec61acc08c8081020236a484088c12d3e0b9c1848388820319b485685190a0e14cc327880d2cfe04045e58c0507a630a2080c66d215a193c406967f0d1e053c4698289036604045528c0b07ea20fc421810322f61e041e190a1254626342bc8395061642041848dc4820319b4856864f101a59fc1ef867d091a0edc2c080470879020626480890d66460c33690ad2d3e1bc42a38101066a193c18781c52ec604fc28381190cfa212c8ac80810c920fb4246862d0a3259fc20481f1078616046028259185116061db810307ea410c21e87c7008a16044de43f5a19e302a081c83f107623e486290431776103430f8433015228e2040d69f1fee1a3c33e866d091a14641d883c1077e0fd41ef967f0046009c4c681f11dea43ec1698c8d295635ac21e8c0517762a9460585ff081a187c4678103219e233441f81b722f6020485087110b2a1c1221ec40f08d6410c89b87c70f8a1f243c987ad1082122409b84c70f7e10f42ff893516b6107c21380c505d910f68678c2881031e4c20f8427087a020404c46f1861e132404491830cda42b4359969f08ae1164295890307f70e247c8430f899202248c1866d215a15042a28a0d136904fe044830f0aca04fa187c5070232132404491830cda42b4347866f2ec6212cb4f84572cfe151c3ca8c13157a30c4acc8b5b16ca076c30383731fcd04fe2838119099202248c1866d215a1acc347866f2ec6212cb4f8903000a151c21a813f182630c43bf8bd6827f04fc5de8c07154e464c3c98831115904fe67383611d36329208cc4c90112460c33690ad0d1e5d8c425969f02322e745d48a87061e17f44f7854116ea141c3eb8b8e8233132404491830cda42b4347867d0cde1accbb1884b2d3e) (q (ReplayFast.packedGroup 6 0x5ba440885528b030da41b28a692c2a15ce5af96ea8aa71854206843b085d11863a891a287eb102c1b4836507ea29a2205c40b07ea2a42205c36314e6243c230934b00422824205887c88c30d8c1b48b2f0a120fd627f836107ea03348e9928b03390fd623083f48aa332944d8446189fe0da41b1846114110fd61fa84d9994a2af2205c0b52cf90fd636d83f50142027c05786db09fe0e1c205836513ea277221ece7d0335102e23089ec87eb0fb42058a91157a27b430f843d07ea585221ec40b13da10f4548440b88160fb221ec4ff087a474c1c384618152361a21ec4ff06c24fbc0ce819f251652041c386bc88170d946528a690c3e423437143f58dc65b0441f43eda7822a121efcc910d5d0f4e4a48ab8879f30f49c486aa879b180c6c143238bf60c8a1d5c46b081e414a191c617051a3cca182c771107e4cba175c41106ca0574ac48829104e5d043b9865713950b46aae8384858339947674285889222020eececf192e39ea0bcc0d50385052618284b2828b1434008412f83163252079c68f0d7e442486c838106620a9478e92b70b7a31ec637831905d6134a074c40f08c1039e3008946812f03cc91b408d812e02346c2804b0ffa06046d04097811a36140c68da0811b02346b380970316368204bc08d1ace025c0c38da0812f0d840278d95009a35c40258d47003634cc9d98d6901ce025c47094e3206e369c2bc858b115e0da44df4097803a01841de8d330096351c0268d71276635a404b8d7f05a20d8434a40e7811a359c07482b901cd03a60258d47009a35c49d98d69025e2382073cd910096351c6818d8f0e361c843c3871303ba039c23e8d9c81cf14ec0278d9507c2025c6bf804d1ae2039c4808da7091a15e41e6408d811a03a46b488e12cde34cc142812f9b22025c6bf80e71e2d045e1c8800681d303a4699808d2cdd03a60268d7100964ecc6a3408d809a35c40258d4701d234cc0468ea9018e001c12e93b31ad1023615c804b1a8e03a46998d8f0e421c74018812d009e36540268d71062238346d381171ad204bc380804d1ae2025c6bf8149011904be0278d95003a0f841e741178572012c6a380e91a66363c390873f009a4c846b840e98572012c6a3812d012e35fc0278d95009a35c400e806105ba35a4074812f228503a60d9804b1d5205dc3fe4097809a012c6a38a6107560b0404b83231a65025e1e98d03005e013c6ca801d00c2045c6b3809701d204be1f083bb1b2103a61d5804d009635c46a3812f028a03a41c78d5702f2361208bcd03075601340258a611ae208646a3812f00ba0c440c2816f1b0a355c0748da5022e1c941c68007225614cc2988d9b1b3a0fbc9cf43d38306063c1e98d6685830b046b483df04ce09746c283e9871a001a1efc2b900360b046b483ab009a012c5308d710432351c097804f1b2a0c44681802f07be34cc5ea82c30e52361412d8007018624cc78c83e11b4e538c6c843df857259ba1e9c38f1b090b0602582c5058234cc6c2818502f21ff21d5c3ab0572012c6a3804f1b2a36942488d9d091a0c7c02e806109a659bc2988d331ace0b1416194171ad2096c6c243cfa6a236421d5c3ab079e012c6a3804d1ae20eac1e987670aa10f4e0278d951b360f8c026804b14c221246a38da5092236746b88219025e0c445ae87071ace14c4465844111890f3e6cd804f1b2a012c026831f1a8e36942488d9d1ae20864097855106321d9c152884716ba359c29889aa8757013c6ca804b1a8e12446ce806100ba12346658da486b30a6400343238e4e2f520a4c2151ad211f499b8d90828b08641798c7681cf11f4046c6a91b3902161638d8e800f083c04280071d62039c046937f01ef033c0a481c281cf001c758808d041e4dfc07380071d6205146e58085000e3ac4046820f26fe388c4958f311e6a250c38d87210e4a03dc5ea848d000e3ac40468e23041e39bc9bf80cf010a52340e18f4300e653b496c8f3e81ef02140038eb1011a083c9bf8e2312563cc47a382f105e63c4c21893cb1e820eac77f80f726c1083e7a280071a45073e06a938c827352048559081013b1284680408d813a0234737409d810a506c8b78d7901aa346c04e8711126d027609c8dcb19823ce404294a70ae63cc409a871f013a3cd40a2c18d1e8904e60c38f4481cf033468d409d9982569407382c71e62338477f4085810a3d142968f46811b05d47a240859d62001e0d9808512ae001c0bd8f44800f0c8c68d81b3010a255ca0c81451c463d1ca738f4101ee02346628049008604e46e580070e0a1c1c38887211b1e0ae404e864f1e8a13940c08f35058e3bfc66e8f3b00ea073ca30409d9b96021471181391e8e06cca0c8957011a33140a294e71e8203dc02180070e0e1c846c7820f11160d62003c0851c460c8c10781b32832255ca738f41011a331479c81391e8a06041e78f491b96039468d83d3020a1c8404e841d07be3cec77f840107821564003409d8e2602721efc41d266e3cea1e7c22104360f3c77f43d39e6a372c1638eff06b23d2410d83cf9e260e5618393ca86b33cd46e582c71dfe1aa499b96cc864702140d980cd2831083e04281b30646255a0a2c031005e372c0bb8d1a81ef0fbc1f183e91e863cfc79d84a3241d02167a381b9041e3d0c042848d095612bc79f81451b9600c41ac83e5008e) (ReplayFast.packedGroup 6 0x26c28391fb12fd026e4e8804f0092239c4b5809b11b20df445989d512120ab4b1e85168137045436a4057807e02fc02b809b00ba016c00c80170092012c0e189590f3e1ff43788e8b00225d644a640bf807e02fa0e3c9ab0bd102fe0e3809b0e4d015e00c80170036007402b95fd06b2218202bc0bf01365d4c0e38509042a25ac4b488f112c6152c02b8ec70bea17e459a896e842b026c0e38509017e012410a857900ad0856ba98a0512fa11b4a838874838f013c02488e6817f013c025850b29c9015e43188790022015c87588690a1247f204dc09b2ea602fc4dc887903fa006400b801b003a1c14afe40bf80b601741ac80bf038617a443040bf86b2026c027804910c2239c36a850b022a218a04dc09b11b20d64429409b86fe1c4a02bc58f0b221aac3468870807f098488486df12c21b7c130862d009e0074024804b00c2023471b8f8b1f120f8c01f8de1073e0f2c1dd8f86807f015c15c82611f16013c7c483e30092023405f804d1e3e012c71b81c70dbe18b402e805b007e017c03080310256363c7c987210f06383438381a908a63e5410b82151cf642c40038f91267a18ec2728f4d12ed015e1308f8b009e3e241f18049011a02fc0268f1f009638dc0e386df0c5a00fc02b93e72cde3784018812b077a114c3d287a3042e085438780071e0e026c12e8d20877b012c71b8049011a3e4c0d48e7b21623e44272897d227a227a1cfc0bf08a61e8c38781a9013639ec0bb8d2080af007403088e11e0e015c1de8f8680af013478f82150066013c7c48049011a012c71b803f073e015cb378de0879710747c881911a41015e1f180bf0256015c3d286810f16444c1e541c78dbe0984316805d009e013401f8019003a01240258061011a257c30294ff22124c2c08588e1077a370471b8f8b1e3e3e246f08f071f0e02fc1f180e50256071c10a839f00ae1c043d286f30f1610641db841b01060f2c7fd89b28dab0124046804f00961b5236fc261009e0124215808c8dab5b8c721442b9f1610ac7c4437d809a012c36a42618e3a09841be895e84c3013c02488e704c21c74392862700ba200c30386470b1e1b7cba98081090e1424953472586fa276238ec2610092023438e89610152220a38ec7250e391c9e024808d00ba016c027804b00be01842f481c30a123bec741842b1c8606a473f47258c4e3d3486c8049011a017402d80a910e217a433f81c30102142442e886322aa21a238ec04f1c0a255402e805b009a0124025871d11da00b443088c503fa1d1470d81c3022a02044a2471d8c4e3d344a883650eda20a4ac4894b24363e5c4a681e312891c16024808d009e0134790842b1e451b7e89585e98092013c585808d009647d40d3842b1c8515e6054808c84c3013c02680491c0a09844738fc11e4e1c944aa8579107e17a48bd85b312a2428448c42618db61c14130837d0dbd0986382848712be0204382804f1c0a121c72f896f127626fc392883f223a1b6c00e80611046163c327871d1c4213fc13083bb1a551c7630f91cf13091c160278e050e4a210437d883b0dee1b6c38280810a2e02040278e050e4a20ec37b801d00c213fc1dd8fdf20023efc4b39147134d09861308253103e0e1a382c6db0d8a1c148008515009e381436d801d00c2265c1dd84bb1fbe1c74496900512a11c9686790e112a91c764d089931b5a440a389c2ad11791c1628288fc8de3006400b919c8dbf27644ce804f1c0a26fc867883f0f260074030893b07763f7c4d696bf12bd099e13381988dab0cc4448469580922a7a1acc62d00b6017c14683588ceb1804b5492988cd31854b4b461ba57a29e4008460388e21b04254419d833a5a0c0d044a18942353a2bfd575246915f61a1909b0655147e34792bf0cf513de34f828d112a15fc85385c91cf113cea8c8f5f1db9129e224840b9d66519a107c4ff041d0fd634495ce84f31424b5e84f6841f142490495392c720f749f085e509ee474c313827916c22cbc5048011051a239c2a0820f01ba4e2a13cc0090a124f842f284f702ae13cc13c90290ef61dbc35d91d308ce4824a9c963907ba0fd414f840b002230cc344874b17e1102e2a08ddb03664c4a1fad20915722a4455b89ed1532004447383c9051a3a4479f4279a60a564c4f641ebabd65792004c3d307ea0d8c2be8a990816147c3018011150a0c8cb0a84ff0a1254e400493ad10fa09e42a0853d2412070442a8ab707ba07ac1e484a71f3115f61919615296e102a28fc3232c2a486c205c3d30646102cb0a43238a3e0f4c1fa860306c62a140dc832313d9147e28f83d90af9147e1e9887d03720fd41b18dd3150a10e428f87d511f249544f6460386c62ae22bec3d30afa21f430f931b07ea0d8c1f6457d8aa22af21fac3d314e62cbc1fa9615037225d42be85510c3e4a722bec3d307ea58544ba81b90afa11c4286964d0c060f6422d46038a1a2cbc77196411b3202a450445cb829e0cea2bec3d316722c8c1fa9615165e5b7c3ea88f924aa28221fac3d307ea486c5978b23081a2d8421d850909fe58e4b5d920900222ce450285410a7a1a740e0857d08be15bc3f4440b870e102a1e9c36506d2299c1e98ca506ca0da42e5961525c21becb758a688b970f4c1fac38707e9160682c87d087a70da41b293c113ba0da41b28a690b02486c1e985958152)))) (q (q (ReplayFast.packedGroup 6 0x7243ed92a301cd17fe1b390cc81cf19741b38836802b0724afb9019175217f400a407d876e17fc207868706d21b240738831105e45ec3c987ad2546109c8a781e103be01f41f880c522d11cf649a862e8cbb40645d4462fa03207245d485fd06d219720e4c1c9150d078623583b7220204dc24041c98bfe0edc20788bb117e15248218935236a2d6c3e387c50f92163c11083f30f261eb4419841f25fe440421a80c5026e1c0439e81c90f2218bc3078abb03c2400455e41e18c0a191a0e4c1c903c120b65568449150d207e0548d7690374bdc315cc430c5519d61db840f208624d43e386312bc112ce91f84b284b32c8c0278b2f16c21b7c5ab862704b22ce440d93e1168a19d43038eb70c8d09665b090d90dbe142c286825890372ce45979203169d1a4e238964d002d18ae632942108be053c2a344838a5a120a27ec78b00e61dba241c529000909665978b45169e15c45ab40518872206c86d851c809f0144505838713f65c7412c8483140206e487088410df613f4027881689fb2804503843f21c5120e0288a0b13f213f450396d3087617ec7c9883f1f161fdc29784832b0113f64fc80511416020464c89fd09fa3abc4ff425980a2282c50489fb21c220ec37b91e513f101464fd862b13fe014436f8a0313f2410c47491d70f921a3c504883313ba096486646758b1e16a48758a0480a318ac4ff80511052439482189f880a3281c02889dd0cea5bbc50446758cea1a4c50040518cea280450389c10c5627fc208868926d628248f592f713f207942c7843b23ee014450146758c5627fc1a787c9106619d450396ef2032282233ac62b13fe1b7c501857113f118ae33a89fd0c5614244fd8a01103e281c36f8a03240627e240fc62b0a1228044fd867513fa207c33a80110c56142450091df13f9207e8f5881e8c574364503862b26f62802315c67513fa27ec9f092090bca28141e4862b247a3f02413d3072ddd19d64fd8675296e280233ac3d9140e146428689f908b658bc21f8fc90a0205ec5048de70d02483423e8674903f2f9c5044817870e3b3a308c1650b550c1e18388e28bab0edc5fb42bd853a1a24235840f0bf61ae4308869f0baa0af23e0c44921c61f04af3453f84c23402196d45d278507be19681ef11c5110e077810a84ff132429f423fa4ba59ec0548443047e516413f4811ad4e151a407c1c50a8d20368f58ee48abf07f42af83c90fda1fbc89286fd29ed1f8e2de82348fb30dbc37940138c4a115c00945659c0a16a43478c7d0d5a128c9c7902d067242921eace050c4a181c2c994050752115c1ea43b38aca0eccb3947d783720e64482877c8fa30e0488447cd853e0d8c2ee47bd851a001a28fc52d0389005e00b851e8237005c08d47a5802e26223d1c017136914fe00b853e8f37005c5384271802e09c23cac0171d99155600b8554846b005c11a41e5802e0792002c017000916ae00b85aa838b005c0e245e3802e178a029c01700a51e2e00b8e9e8f13005c4864787802e40e22d8c0170b611e0e00b90248eff005c72345cd802e17323b7c0171a211d4600b8d3a8b5b005c2d64649802e19222abc0170aad1d2e00b8d5881c3005c0704745802e4f72396c01722451c9e00b8d9680cf005c0334063802e018a392c01720d11c7600b8e388e27005c9d64705802e3aea379c01724611bc600b93a08dbf005c3e646d5802e4e6234ac01726e918ee00b93728c1b005c9b445e9802e35920f6c01703d915e600b93668983005c9af4453802e4d2a20dc01710c9106600b93228797005c98843bd802e458a1d9c01722710eae00b8c68873f005c819437d802e4aea1acc017237d0be600b90c08503005c87e4279802e431a137c0172501098600b9174842b005c8bf41cb802e35420e3c0171205044e00b8d30811b005c8ab4083802e203203bc0171fc5018600b900280bf005c416402b802e00aa02ec01700ed016e00b836f237d012e7258e110a363922024c4c10376148201fc43f1055006e31385f2802f00fc00b801b0092012c02d805d0a72271a02ec04900960b5a02dc03f002e023400d404f9932063442b401d8c420a041c682f8802f007400d805d00b6527c00b8049009600742728858802f007402f80170db6006c2958512803b24e40ba8fd6803305dcb244017807e013c00b805b0036018422f4017a436020c00c8017003a105c0b680bf8c4e164a04dc4ff04f1023629986948107006c024804b21b214cc3fe404f803600fc041852b009e017a041c939009f00fc00d853b0a6624a44b8804f0096020ca518fc0810700fc00d85330a763f5202fc0490096216202bc5ff0755013613781951e6d00fe00d805b00c2117200dc03f00ae006c1ac8861038e00fc02b80bf003601344a08215009e01244b088e70daa10ec2838fb7013625c2026c057007e006c05f826106b2016c02f8299000e0a44147885d108a184c2fc86b50092023402e804d003200740258061077647948e38cf51f963c947288faf106220a44388447076610647f895730ff2545c0858083039637ac08988d684c31b141ac84ff158108564a09233131502fe00d8359017e140c43f40bf80360d64306887e813717a424885311f8d006e04d89c92dee006400b801b003a02fa04dc019002e006c00e809b017f071cafe409b92b22744027804911ce) (ReplayFast.packedGroup 6 0x27b480581d081cf0f4c1da850b25e20eec20780e70c5a0962073c62705e2039c4b6846f2a0e0d8c2338c851531039e07385f5048205742368b532cb21f0a1e9c3b50c4e142c97883bb0a122ec45138b2f08da09046ad836110fa07461978607061e07bc02e83bd002615540e843b58a164bc41dd840f07a60ed45e98a27165e17ec30b8b530f8e1f2c8908e92876b142c1dd92f107a611b420786bf07c22944027815d16a61f1c3e588f92242217c98283c32d8627b496692af0b1e24d41da43e18a160eec97883d308da1654a838b6087a72fc45d88a2f167217ec07343bb837a11b49788986869714a4241852b0a5a140c27f81e50a3e0d2c313969f25ae1b7c24b81d1a00e07445c68bdf177628e45a28c0b180a103405483c90c46090421991250bb10746313846b076a074449a81bd07762e821dac3b516ad0eee8758b72876b2924a838bca872b520497a8196869714b429481e509fe020428b43098c4e0152179c58d2a4a162202fc4e100bd0bb61db83b526590b469ef95fb0c9d09fe3478c91258509e61f58fab07c23eea13bc69d0e8108b676c82490d2a0c62113c477075d087e300840f1be508663d892a2841f1a3c27e41cf86c61f5a0cfc6bb1c790506360869282771b44107404d8bbe013209ac08104fd041636283d281ef17e450a40f58d3a39da062c197244e068200acc31002a304a060ca85164621bc50c40bb8b621aca05cc64b0cde1c9c35640ad823e049423a80f5199d0166060805901763b1202cc0c100b238bc0568d85017206a409d8d1e815b52f47bf80cd018203dc6688d1f033e0314061852d1eea02b479a40c1826a03040a08f7d22d604146c280591c5e06a413c4141818214647bf8435026a3dec07b8dd92c2611f41fe92751efa11748bc80dd206e489c0cb4105818204d4082916b026a03dcb2080232c260eec06793850181041609a851901ee534c1fe9612818304d47bd81411ee603dc6ec80591c5e030476281a31cea1c547b591bb000e04141a540c19efa09e40a08f73026a3dec07b8dd91efa584c02c8e2f1efe14b41a581a9018224ac6c2414181ee04d41d19612826b032409a8f7e820b085c111821d1e363d441ca8f00819304147ba80591c5e03dc6ec812b0062050476287150346032473a8f7f2376001c10c902d091a128c7b983e3039e2d746dc872105e2363c15c8c651bf9073e1128223039e3e0210cc0591c5e3b1438a81a3237239d20e7c6a91ea105067be8151020a3dd402c8e2f01ee37640958031008605d40c58e751a3e06a40628f7f1b0a467c895892b1ee6001c7a883e30446154438381411e021ca424682f317a9041620181051cea016471781a90ab50416a8a805929ce1c5207bcf7f020a05bc73a80591c5e06a46c281cf01ee04120e7c52d1ef904ee0b88e74826b14a47be410580b238bc7628f7d02f6068c73a40f18d4e3354507405980b23dfa058c28f19e1016602c813b1ea202c473a81050a621294784945b1bb204d48cf8f73008e51cc7ba80f10282073c68f40f19ea208641118227043e030478d8f351f023c040788f70828309dc7868f70820b016408281411a3e03147ba853305d104160828d1f028301640c58f7c820b05047b984af020905060588e75005e04ec7a88f7b0282459c3888ca6828304ec7a886550182584a09dc05919a2244c3378f6b18be4cac1848e27294e142c16840e3861608b46468025041102c602c81751ef9016602c8f730162038c082d20f2902584a071c0591ee60fe4058949528b50166762805928ea39d40718f51034a516c6c2801f21f603ae1c9800681c702c40714059816252047bd83e51d8a011c05880bb00b2038e9958f6a80b3584c02c80c19ea2087c06040599ef63764b098f5100623b1409d87070ece1c840718059266e1aca071c1050656038c1788126818315ac78040b1818202c42528db52c2503060608cd1122602c42528f7b095e3dcc1f280471d8a04ec24680bb2c261a3c26387bf0d4a1a347c0807505da3c02060c0b1094a45ac7b594ab2936584a05dc0c10176347c0668d848163050407584ab19a202c408f4655828203ac6688219044e087c78d8f811e0215a466f462faa2641244558025060e555a2ffc1e50a810bce17882f327963c6a2b5cf5119a2086411182271e363cd42b58f808ab7534c6c245519bb2076c7a8805926c2407226cc53124dd09e60ba8e7481e309e42b4823119a203c4a4b42798e4e0ec4b094137826e00c41f78c5a811b08c40464239847209e2244c40326b108ae115808c869704ac018804307ca2f32056c0ad08b50d26684838083c3184c30a8bd683bf32ac6808384839311e401540e78822057476386610caa196c331957c813302a41468615087e19a440387470f2e426492e407f8aa2136203ec6b908220d2a00ac1c908d618bc2079019002a091c1b9807d069e0edc3e3807f0f263d2c6dd8607187101f680c8bd70c5e0724235807f2085005631781c9203200545b2873d1222245403e407f876e1a1c3e387c50f9245ec3d688332546122416390cc802b1cf40e4868701ce156c00a882900fe40649dc8ba880ff005441487a90f1a1cf4073855d0392077c2ad8033053e1a1c20785ff08d64bfc88081e10902107c06282c707e61e44380870f194e026403f83488f2340644eb40e7802a)) (q (ReplayFast.packedGroup 6 0x27043d189f303820a3470a8006843707c49bd8b08842b05a417c923a83e340640f841fb81022ba456a81fb15e211b43ce87c9108208545838567219e2c0a10ac08115d22b540fd8af108da5c543ce41fb9d9207c6583816b95aa1a042308ae0821300640b5954b003205ac193907502124adc94d41098032193c2de86a91f6a042411a416b854e405c0f881090fc605ac00c88b11e3a0e2483a416b83e205ac0b480ed0d1e189c88481fb08f60eb42c9416b854e1a3c3618cc70cf60854137847302d6436404a8c6f0c821aaa0b5c3590d1e0a9c361821b093e38141c4862f06622a0202fc2a702d61a3c361835d274617c402f867a83e30a9c8278f9f054e413c0f8824f20e9086e95b838883e30a9c8338e272376413c0f8879f0696086a0f8c2a7209e07c410dc25d034107c615383710d1e1b0c0f8867a817b02f466641d98a0a06461a590d882c71b0c68082a706ba41d418381d902ca098200cc01900eb0ce40848fb4803301d419b80190b7e1aca03ac019054e1a3c3618075042a09bc663867b08e61b0c0b286ab082e357203ac85700320a9c0c890d900ea0e7c12395c920ea0d74463821a80eb064486c83bd10ae0a9c03a833102c6557203ac0190456036403a422b854e3ed40c890d9077a006438e95c9045655720c8c3bd054e1a3c361850f050219ea00cc2a70d1e1b0c00c9067209e054c0298233077a4b9c354867b2ec241d41ae929b07121ba4b34806398de143a00cc14d0d1e018c153923b048e00620c7cde1058e3c1a0a5c71d0c9d04c60a58007005e00c40988d07031e06540c58f2e831f00c40988dea829700bc01881311a0e00cc12e8dc2826300cc017818f1a2a064417180590d1e04c468e80351a4a0c5c084838f0296036c6894191914204c4017818f0066345418b901904b626641b48058831f08e40c7819100b2404c4cc84230de625cc9f1892484731a3c098831701ae00d40c78183021201640a5963b1eb5052e11c86ac826300cc0a5831d06660b7416d805902ee060c0c894651d3226641c88365000e23dc129813086670c740a5818f021601640c8901313320224211431d805e00cc01a8d251a2a313c45b939b0ada03ba18bc02f000e0c5c68e831d0726344a18ec185071a016218bc007031e060c9d3430980761aca13aca5501522f5a0a4c6790291098e0a787de80eb37f412393f304da192c1ae816f02ea20e403a9618845705ec69f421b8f46058e0b18d3e841f315437441f189d214120b1c1690a09048e0a5957e823b46ec42c401b8d7e006a046c4c90a6e07144e08529099e134425d811d175202348da8c310d1a336c67d895d0f3d0476264811d133e06f208ec6130a6e071425d8469011a1a6440290b9051220fc41e883b211244a486284990f3a135c0d48a190bae5312046c5370a5214d462286a91cc501560f285468077015401d814f03821c7486c8533061101560b1803b029e070438e812306660ef4046862500a9023601d814f03821c740b1812306660ef481081c7010207c4014955502c6048c1999021010200ec0a781c10e3a071c1de81f1004e5004710864f023a13fc115808c823b00ec0a781c10e3a0ccc1de86ab0cde020428b853d02ea063480b811c83e30f74b22411d870e0472091c03b029e070438e812311a61f7c327803d0a7214ccafd8fad1bd211f47e84163807607041074131a3ba5434469411d8d5619bc18e403b87c2116422b81c7000a048c3d1803b03360dcc040811d0fa2145a08ed21b07f500ee1f0845908ae071c01d86a50c7218fc3d1875122b202046578c9b023a05b407d81631a1504760b485172212371c7f481fa80770f8422c8457038e048c08e82370076001442c83e1000a539c72c411d87c2116422b81c7000a048c040821b29ce4fe40f881311bd6098c7738ead1dda089423e8ed5062e033408e42639fa63a2423e82630346393a131cdfb044a031c18b8fae8437048c1f0845908ae071c00281f104c6086a0f8c031006a07c46f183a31c09098e1f0845908ae071c04093f8843700147ec800504c60894110821b1dfa4f2c7874263800a04c428c827504c60c5c0029618862f18b41d182d10aee15646d5932884eb04c47738d351d5a358c1f980bd293a35241d187f0824702040a5831707c2116422b8751038e0014091810b2afe007c13a889a862f060c0a581870fba061438e9021116e454c00783bd00a909d63ee80ae83af181c13a416382c605a40eb8002811b13e468c84cf011a1202115cf1d0232193c710921b010205a497a838704560c5c1df84750a8e10243a243178052089c18b866f203d08ae1ee83cf005219bc18b408d899e14c429d808d0e4e08ac04180b908a622c40ec448189f2256c336874b033111d62678648885710ac6c543eb89a2133c32488030a5e43621f2c4870a6e071429490d90a6a12ec04084ff07ca304c5d48bf508d61e748da87c5186244a49f38bd70e4630da1f2c4ff0a6e071404083e517be47ec5d843e58a6e071429a84cf09a212ec23483e507d62e345dd8c050c3e1a141db84810f523fc485c43eb8a6e0714b4291fb1d5e2dca1f2c64916810f8e70e84fa87c3151c1a5854487a740645ef43bb8b721d121dac5350a7207920e8d2472811039e28585090776103c97883b50c4e039c517804f16a605743e59121260a) (q (ReplayFast.packedGroup 6 0x6e444588271641222e0dc83d9037a14a436f8b1d0bfa5c121ecc52907b22c644468b210dbe2c548c48b1c87b314a41ec8b210bf2222cb938b1b253220cc37d90f921c5223658a8529111a30ec58c488d8c5a223458d89c10a1217fc027828d000e224606d938a911b2c549bd850d17ce06f2445d6bd0c5a116c87c85e50dd2138c7e5488391062a9c2b68881168e0d94135488191062a9c1b7888b14762234608828d112607bc440800726de0a6484f80df171e0f04695488d91062a9c98781cd06de231c084488b910656fc5534883910615b41b4888586e60162441cb471106090451d4883968e0d0c2b683690d06448441a86ca8a83020428b8540910301642b6888106ca0da40bd8b47154e228c44981db180e4d045c7488186ca0da45a3930f154d121e243862e90ff21fc0e0902c90ff4e3429bc5370a623f5a43ec40702a6017243cc68f0f1647e435748758b9a28dc328c67f0bfa1942438c581054218120e4c6c10392005a09ad01902690fb680c83ec811b406404641d9a032076213ad01904e9039e80c80e683c340640f04015a0320052060d0190181031680c80c484b3406412c407fa03201fa004d01900110c8e80c832285cf4064173486da03239ca339d0190ce521a680c89c290cb40644524863a0323d9a430d0192c7d217680c96148fd340643f44857a03221f242ad019244d09a680c826890a7406485d484fa0325c6a426d0192a4d212e80c968485c340641704849a0323bd2423d019200d211680c8c18907340644c14837a032260240ed0191861206e80c89d29023406446f480da032236a403d0191619201680c8ac88fc7406457b47dfa0322bb23ebd01914711f0e80c8a4e8f7f40644f647b1a03228ba3d4d019165d1e8e80c8bb08f3b40645484797a032308a3c6d01917f91d1e80c899a8e7b40644cc4729a0322ce2393d01914e51c8e80c8b448e2b406455c4705a0322bfa380d01915551bfe80c8c1e8da3406461346c5a03227da358d01915c91a5680c8b128d2740645a74687a0322f92334d0191729196e80c8bc48cab40645214641a0322f4231dd019144d18e680c8a548c5f40645fa461da0322d9230dd019186d183680c8bf08c0b406458745f5a03230b22ecd01917a5173680c8a508b4340645eb4589a03230e22c0d01916c115de80c8bba8adb4064609456ba032303a2b3d0191865156e80c8a648ab3406455e4555a0322a622a8d0191549141680c85048a8b40645b9453da0322e9229cd019143114d680c8b8c8a67406456c452ba0322a12294d0191645147e80c8ba08a1740646024507a0322922281d0191795140680c8b9a89d740645584419a0322d5a15ad01914422ca45e2887b17850abe061916884970abcb14964d083213ac306407780ee092c2e6835f08261054015c2b5005513f680c8db686b705a41ad44e7844a168226bc0cd21063152263d2c329020e1c839445fa656520496142e386620b8c1bb92c285c7117c17188ee88bf0cc41bb88e287fb0abcad6400f8992142cb5c969f001e131c22f936f07fa060c62a445f8a16132429e80dd2d3e117a263c50b0a7a0374b4f818508be0ff629e83fd2c31003eb5c969f031a062c62a80db001d12de218928b0a8d06b63e387cb11f21ce492781ad086a06cc2a344aba9ce52f42a344a382d2026a24fc1b91dde4a2c6d043bf8372160429141218d8211c404b850709fe41dc07c9539099212a499983bf0242586224cc18702de13e2239c4730cda12dca7486b0892f059491d4487a03204545894329887e1bfa165c3290595120634d92e886e311ac1b8447d808e010c24d447b84624d6a167c2cf0c9511d6632904a88a7139c382443d88d21a140cf42358a1a08d2211c2a103fa18747ff424f8372093a17cc6f32c7a05a427182f8882f1a8c65044098d821a3c304895d27790fee347888501e50fbea0391d31a5d0f5621f8ce286e306e41b843bd8746403a1dac29f06890dc6813879c858f1ae411940d980d603641634359819e1af2199c3df07090c760a68810862f06d4194839885b727a454696e914fd0b1e97a9481033104d61049209076a071402a8135097600445f88c33181e0a045e942098a5a0822140c69d117109ae1bb805884b7057472e42538c12025a104c52903c9009e092812700e2009c012820905e503e633c82af01f218ea127c2a108da057492087332029003e949800e812f4ccc04080968473033ca5e8f52812f13fc28393ef012e51444269126846b54e40a04233854211b440e8b5308da597a115d5710879087e20883c919b25022045c08b04d5086e1f794ea83f705d4729400b80161bd20f8c0a9165905ae10d816b043e2bc40fd8ae903e20f64582421fa4662b520b5c16b161107ee0fd81b903f6087c58384bd222e4894578836506d22b148ad8a5e843f07c4582856716061a742a58c990c0a53fc28092a914be2bc456a8ac50d120a7c8f341fb95f607ec10dd019160d07ee0f88b0503f62c24246921b15aa2b8457888d50f8e23e410d8ac513e659ec1e483d51605086e1b2821e83e3086c0f88b090c5a08cc578850915f608ac570423395c207c4584821b0c5a08cc57d834b138208d430d9465103508d6583890722a108ce3168519045706e421f8233120e08aa119c45b101908ae04c89f28437086c57d81f11612) (ReplayFast.packedGroup 6 0x18048698a050027189430385a90612004c1d986ac80871a040198607006a1a3c1b285290c02434c50286251c0a16a435583f92e5500ce079803500661b0410c83370662167a019c0f3006a08641988385006a03cc10c86c106d238dc019804300a6041c16940538d820b7c6f0833106721a3c1b0904f1e0e0aa49d986ab1e3e505418197430b61010e34786a9095a33dc7ca82df1bc23c1c6c782210e421cfc0f3855d203e3e1a019c043006a03cc1b2821906d20d84238847700f20b740c18f0710fe55ec35485290afe00cc7678f871f2a372409682210aba014c5aa8f8b089a0bb203cc4770cf213548278de103d2363c07283ab03921c6c73d807902bd060e01a868f0d560cc419c836501e60d84294857f28c61a040c18ecf1b920e7c732805516a22d348ec8ac283071e240c381831a55086634783611f42106c10c8f57071e0e3476780070172331c833849910fe376a10cc3850c12131a079c3ad043200d486c856501e50eb61d6821906ca2d3487c83be884f48cc29443bf877e14a210cc3650a5207441d6803506c20e041528331256e4b9c95895d709760fac07f81db04322d521e9cb2d16aa46245a143ad86ca14a434083ad006a0d940278617051a42d4245858f03a23c741c043ad86ca14a42fc8365009e579482c8808806b00d41b28369129229a42fc83ac806b0d941b48a6707a601fc1b28369216200d21e9c36506d229a41e985fd0dbe452a1e9c36506d20eb68a88034874f1b7c44643a182d214121a9c45b0d7e4364701835309c614121a9c08908b61afc06f845d1c064364a2e912b07ee00b4b5b811f00820dcc1a982f91cb2143c04a83ad09690d4e044945d02150d366ce851b1b350bd661a8e2705e90cae2fd95d2815f5b9405742f5890a3baa08cc549087901ae039806b099a1e2a007c4c9001e205201ec68d22b23f7c01e85b320420ffc356811924320b7a15bc2711ba901f6872841122ca136c330833f00f90aae63891a2843f36bc0c38e508407055c11441d1a2123e4c1048f90835b05746c591d31cf504fe0b887b6820b12dc94581e481df008c97892a118ca02cc8259407004f47c4b0391ee80474bc40118027002203bc080d7012716070402a40ef826a008c251802706e601641b48089048e0044003828d01de1a3c65581ad23ba224c35586af074e46f470791f900aa05d4b0c40ef93b627944f189df022a196446a40238046009ebb281048047008c178837f25c9008e25180230122009c5ee8a371772157c60440278122008c09a8027144a28b4526834f187e0f2417a87c4804f02440138baf179e04540fe813f06de16d41288e1709063862013c09124da02a41d08027054e0dbc2da8251011e292c5f681fd1ade0bf46b64027956a157c54b4023826a128c314920925ae009c04880ef03a2163417983c3004602d434086b504062f7451b8bb91546045423480a9053a31440804203827e0d3c94887c5145a1eac4f5413f975e04fc54741d181220d2c7b6837303a22a3c54b81151a8602a44f541d186d20c846c08f4f037e522a077c62925ae03ba0d6c62901df128c35f868f06de32aca9b808705e603bc9e582aa826b4bc409a81058992041209ac3d304060cac8e9816125e243241a8835302ae128c09a85d90d6215dc2a2801108da103c26e87c50f961d7439c92fd202a1e740d985ed0d1e32ac44983e123f21aac04391bc826b04d42e687d70a72185423684110876137410f87c70da61f0a09ac0a9026a02442b5811524be0ada09ac0a9002204d43f1884d10da14d41a6843b2e02350209ac0a908da104426e81d1035a06cc09a43d3894618341e987a30f6232cc0de432b865648ea1a6c6bf1a6e35dc9958df5024a1b9c35984a900e601c401385c08657080c97884a3054e0d3419589c1012218342b580ab0e2a15d409485f4865719bc32586ab18ca310ca108725037e00140cd4203aebe4bc489680ab00221bb424186eb0bce4a84971866f0c9618ac35540ab81561832082c00f0f3502ae04885cd0bb2157c2b3404983ba4a5c35e404186de042201ac10514d500060dc860106ca4334214882b11e620c44178829106620d4222844908961e4c844911d225240a439886fb0f02148402483990736088c0558035092637c423e8000806b180424d81af0ca6197c02091152d3a175c9cb888f006a109a000c2230086045419587650ece1d0c3aa87071266529400084270406175c2e7834703520a1c149447d8446180434e849b08fa045419587670f4e1c1c49994a522e6109c2d196c681570d9432b8665091e4814b4e81af02b60a4c38c80aa911b1a0c33f8a6e911718246428514904f0d8424683870812209c56546518b1e3c72294c52907b22c943288abf11162c8444688970c1206f4878883b0dee53d48008b1c912f0f64592889721c22c5244bc5292782225c41d86f70d95225e3408528911b2c6429483d917662c92445c5290d020f648088b248ca30f64592869b0a521944502888d163a433c41d86f711164b0459094f52781223629485fd0ca228141ec91031649222e3408ce4904f16d4b58465187b22c94294865111d62c82328c3d9164a2c5430f869b05e214a431286dd10761bdc8008e2b16390f661ec882716350f661ec81bd0a522c544468b2124361b7c58c86511639209e1ec81bd0a52))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2402386bf094a06446f0813300623e3c246839320563d5c2f58f94810f1bac0e8837324864c340438c8f01b604fa043c6eb0bce0dcc1ab92a122124bc4b0681d1010e1bac2f3910901de150a05ec43123a61cba042d3bd256e02744ae40838106420c017408381863b3c1c78f5701061a3c66b87091f25020e091816f010a02f404141239d9e0e3c7ab81370246020a09bc361282202f60048e9c810737840178361017a063c161823104be07d47ab81370ade020a09bc361005e021405e818f04ba0684004850506c200bc05e818f04ba04dc0d040bd817a05fc7c840bd810a00241b080bd0342141409bc34b1f2502f609b8f57005e053c05e912a826f0e3c067cecf018705d47c840bd80661c9c004855102ae07442ac885725925672042c02f06c202147ab838f1d9e02e4914408586c200bc0e68169067a37840199229048e54a40138e37017a3c1c0c7836b010902f64698153029e097423d81a1079a0794a30402f805e3e4c1a58f90805f001c1368d21018600bc12583611b923b3c0318f8f029e412c6ff80cf1f160c446c580bd0e221c3438787171f26087c2158217026e086c6f082d91c6d085e66b821d044a085c7838f951e3e15a42c293891a1a31ca10fc311000e030c017934f051637bc09b821b01c6087a136c3611b923b3c0c58f9084970fa47ab420f889210fc2a241798d1a00520a8c0390d65032633c824a80c714dc9e28dcd02a244ac064868f05721aa403186d702a244aca4694a702f2001c0a88cd71f2a34846c5807b017a1d4c3888def0e3e128435e8e3702de363c6f040c982a2070c0bc912b00c631943538039041e032462a86ea841f17a49f540c9819200242898f92825700cc33440d587921762031c063019200e46e6406382a2070c031833100de036c06a838902565acc35f8361041e0b7c136420f893a3732095c361041e328c26c406380c64e3406d800680c70a243548151271a01bc06a8c650d4e0c0403186c31b9a3324221812a80c70d840048c55070e1afc03186e88257020c4958311000e37b47ed8da503860894018806d01ba035462f8fcd1a5a39541f8807b02560aba131c3ed06c6225a002c3e50009078e01981e284c305cc02c41c5831a0712110cf63000e0e4c77781bf03821c74a8e4219806601620c7c18f00b1081e1e884b482373794103811a83cf169c485407782d201da0ebc1f705e507261bf81d0833b353469c8d4a8323420495b90aa83071a4c3c68ddd0ca9058e019868a82c3189c883864c80bf1f641b7805e82bf589c09cc1570d02482a07bc02d07f503ce12386c31a02058c0f48260806700cc07b40878cde32b498180b926de192c3a580798a0a0672019c08701e600cc1b08109150603cc043807902721414288413980660d8403c80f3021201d40b0811f0272184445141398a0a05bc77783910305042603a86c306624b9c95892b71e3a04e420383fd09a613040b2879481ef021c0af40ad852e4532043c0f300660d84043910902120d54056816f02e205d4884862721b203dc01681d72c92098c636812d9b6a5862056c10906c200cc043862721b2442407b80ad01e621548d741098066021c079807902120d8431390d9221203dc01685050086066c8a991f282130d8401980870c4e4364096835d0cde181c3d240f78d1e042446387a50bc24772056c0f300f20da454e923314f9021e04380f300f21412043c36901e6021c22d8fcf1f95021e019889303ce05840b2815703221a3c978836100ea02b40798079010e1e542d5828303920c7c144936f08ca03dc10c82211e523f2a110cc0322a22f2210cd001263e20d2043c033112632ac23392f100f24c040438219012205ac008867f1afa2b9c45a81bc843301e410c822129f606f2110cbdb17ba28a42798bd884331a840dc92ee83cf4c3c019419180664c3c019889301e600cc03c815719561a04a318df90d8e3ebc41490e5250e17545c240f3806603cc01181910c4e0fac187803b06121c740df804281e70d84019815f01e600cc0af82a7038a010c19895de83934c3c42d8e0f1145060e08e800682bf01e4019836902be0afc440415f80f20da45d9867123ca20a47f890e1151104b6123803281e70a9c07995de820f16e41dc8f1081e74b9c0b7930e80f300cc1b081690daa0f2c1b4807901e6041c91d82ad025a29f45438a570a1a06f425e8454825b18040198169247619bc08380f300f20d8437986d509c60f2c1b4868123ca20c48bd812d155a1aac2c790a1156642142d9860f05560bf2096d1e510621fdc34080331eee041c1b086f302d21b5427183cb06d21b9c2c9908505fa3f3c16d90b3216e2782083c03306c2478a079c6db006603960b48ffc80f312ec01983610de605a436a84e307960da47bb923b261e0ab403c80e501e60bf494d859281e712ec0a2882d155a381c8f240e582d24c3c7bb84e3150e143437380110b260bf203cc03302d248ec156930f06c20f2c1b480790d361ffc41d86f723ca2c7c53e4079a61e295c340846114b100d60ab8b4a806703cc01a8365006601e4213888280f32ecc0298b4329ea2cfc80088291fe21c2a029c8e52ddd010e9928eee806703cc01a8365008600cc5a88253104e2cea019c365006a03cc019804329ea2d6459896e70a51010e3408033006a1a3c1b280430a52) (ReplayFast.packedGroup 6 0x9f429e4091899206fc0e085b11a321acc0e383d1040e0c2c2c5403580fa15ac03b8605001e162434d8091006a1c542ec964b107e20f447c875d2e9a07dc0df81c1012e159c3c385b1109e314c2c54097853a1a6c03e856b0a963fd201ac5d900ee132434786af230608ec048800f0b12181434d807d0ad6592c41d80350e8a16bc2dc85f510924baa048c077001e1624302869b099201f42b580550bb210d430f84112c961b9441f883d11f21d7421683c301224ba438a868f251e00d6302869b00fa15ac03b866510e200d42604091821a06a425a8467169501f603b807d0b12176430f81210f2e218c98b407d80ee01f43cb8253012e072409d407d8bb214f40dc851900ee1434238843908b63b8c11c8d990152173203bc07d02ae18342ec80770b1202446a9856a812302440b4807c80ef01dc30292f1012317342c085d90c1a01f40ab80770c0a02f405486230482162479e856b01221e5c0dc903d0f0a1cd41919089190a02ac14384770c52075a048c60d0bb2160479e856b017a162403e91d3015213fc28492091ca6159c1ee90f480fb01dc302860d00fa16240488797039216042e685d901363cf42b5409180fa1624048856701ea1c542ec860d07921a7403b860508d212f434490950f6a4bc4b01858081eb024403e85890157183403b8605190a12f423385670bb219447ee40918122176438a807d0b1201dc30292d50b9a1604a3380ab0ee1024603e858901ea15ac03b86050c52321437784770b9a160412085d905e602a431181f7050e1d3c892809081eb01dc302807d0b121834978858101ab12f48c6407d8bb201f405e85cc818f0a94680833108ce393418c40bd8b02187c30686990dba20ec80486db00ee1814a3380a9070e1c5446e882080fb1b6c7fe40778c1a0bc403e858900ee1e5c08a85cd0372176405481af0e6a02ae47c8091a4aa14f203ec2f10122160403e82b08123183404886db05e23b84541856b02ae11a43508b4b0bb10246306871525fa1d74158407d812218342ec875d24b207dc89481150d4211a493081190936159c2fa83c32ead01de2ec860d012201dc2b58509241202aa03bc411026a1ae408a86a10b0208cc4e78b5280930e04000400b87ce002a000c07d22120004003930300ee224402483ef25ea077203bd1090002001c981936f00fa07442694001800201f48848a1d0002442403e81d100ee2f8c51680a903723b3c9458d8a80ef000403e81d1051a28ac21f807d00021ec401985f903a23514515404981a24e2a000c0bd225a01f400880c7000244240e886bf2c16012402c807700121a3c204895d04a2384c04840778092074403e960b0dd6179c1ad404980921bb40e8807d2c160df400886eb0bca442417e9214809344b403e8c3d0022031c884804901aa3e22024d1090dd60004063807d002244b461e807706c20744b0580490bca0bfc7c480910792102454781b9039e3b3c18f818d294e52ec18d407780ee2cb2063d12d221201f405e80110092074407a8567006626dc61e837b205a4e3c2318299244a345c00380c70376139c7ca40f5a21201f405e81d10d52101c07a926f0a8503d6203939481df0d346b340bd809212f47c74049800201f4884912d03a2012460e8011017a513c1ee83db271200a4359955526de37ba05ecf8900fa07448969109009230740088bc1000202a47c78d8b0922200471b404983a2012432d83c91f1201f488481d10f2e1bac2ed912d07ba0f6c9c48107108a16447ca407787923e22024c00100fa1bac30785e7221207446fc804900ee2f0c00880bd112a2b7c95b8037151502f63f390a70dee202c80086cf26d618d45df836115160a249e34077904636343f3404983a244246fc807d0b1e01241e480770022164448586ab172219f4886885e80ef0744884807d0092163c05e846900ed02f61e4912d187a3e2203bc69d2212074448586ab182e19bc34790011dee03d4554829d15f901262c78bc3002216444858bbe800301f4000801103a201248968a3f144201dc41183c90fda449442f8a1280ef163c2c8890b1479012603e8001002244b402480bd00ee163c2c8890b17ce141a05ecbe70f8501de21f8e5b0ef2208a024c049009e01f40008011225a1afc511807713c21a3c95b83cf0d5e343c8e68f8880ef1a742a5863b0bf211a46f8404980fa0744b05800103a23dbc00086ed00fa004437585e50bce442489681d100ee139496a835f2cea012203bcfcb135253bca5c8d7c8093012494580bc80031bb4884912d149a28940778001009e0bf403b40ef946e21d4523828121d61a349674001a21228948968a4d079217340e88a410002285a061c6870cb6157c37f407d80fa0fbc94580c30d79020e0418058810f1bfc933870480fb048c35f86ed094a12fc34680ef010e5834375860f225a074402c8133026e013c28387c30c761f5c32a85f70b2210fc03e93d2826f1bb409980ef00b21afc25284bf0d1e021c37584d713ea215a099c0ef0431048e35f86ed094a12fc346868f01de021cb06910900b2048c1e9836713d609041b38a8f155e484455141238b9a16042ec856b015206b2077c0ef031a3e42077c6ed095e12940c8808722120744077908326e20b046f08f8f085611fc15a40ef8dda129488481d1000e3b3c077845b058103be06386ed095e)) (q (ReplayFast.packedGroup 6 0x3462a386a9010e08dc0e5811d01a2226a1b2c20709590d7e027835d82021ef21adc2a70d1e008c67581d886af091c1ba835c86ab14cc190852a80cb0744032802307010d3e39484190e4e04a440242c582ba1ac42ad912f2b39019636d825100ca0d54129831f06ae0c84358816b0a660d3c5ad87c5058a3cb21abc4eb0a5646d48db893486ab094436d80650aa20c843f1435183d2008e3168022820318b408041618c5a4de2014c161005108861108028800b001401440f781ee00a21a6c5410051041631681048083010401440ad815a00a205fc0bf0051004e0098028807b00f40144339874e00a2007c62d001d0cde3168fe085c70b8c01443278c5a13f218ec62d0bfd0c6e316831c841318b4104431187d600a200cc0190051006e00d8028807700ec01440558c5a01520a5c14b00510c261848028861f0f9401441d983b200a2168c2d100510c2e4588028860f594401443038fa200a217fc56500510bf62c9802881030204014406580ca00a217cc30f00510bce31696a685db219c01442df8c5a21b216ec62d0ce50b6e6ae802885b318b44d742d3864e00a2108c21100510b2e316872a858718b42ce42bf9c4200a215acc7d00510ace31691328563358401442ab8ede00a2154c62d10c10a8eb398028853b53d401442998c9200a214bd54b00510a564018028852718b49c9428b8e5a00a2141c7dd0051081610280288503231c014427dacfe00a2136c71d005109a6702802884bf5cac01442538dbe00a2128d21b0051092eb4f80288473595c0144233aa5600a2016c02d005108c6a028028844f50a40144225a7ce00a2111d0210051087e7ef8028843b4424014421b8d9a00a210bc74d0051085686c8028840f169401441ff8b6600a20fcc5a9005107c6322802883db18fc01441e98c4e00a20f2c6250051075e3038028839f16fc01441cd8b7a00a20d8c62d053106be14b8028835b116401441a1852a00a208fc4570051045e3238028810f193c0144023822e4dbc043802900464de42328373043219540dc853908923b92015c2b30055045e0438023022e05a41b98f7701f21b543739627210a086428385390caa18ec90187b0822f008c282837300b2045c043802300523bbc8998f6f1f95021e0118086818710fc2174087823e1ba42ed920900020dfc014937b051a024432d8705010e1bfc05480c3104a07b4422411f80020dfc01481a1051a001c981912b19fe022408f40878e0a1c04190829d0dfe021c2c8858f1eba21120d0c00100520a340d0868f1956246c357833909de0dfc6fa91d3000e44ac2828858834300a43de800123760dfc981912722560d4402c8cad1c524dbc23291f500523f3c019832104d104261b7810881bb1a2416540d981ba03620c7c3631c6104fe2fd8674826f00cc0ff40f386da03ca099c45f0b690256278809480af1a1402b404d8be20132096c03310ad01d61b7807481f30dcc17c40f581f2155a065c03310ed02f611d887c8157104c1134097a7c6247a023d6610f1900d6111870304461d5c3b4857d04820a4a014c029037200d401986810d9620d43c08399063e20cc37d85230736032c1118521086a130c26284bb012e02ac0c68181032a064c35786432d96344c0fc8edf008e36fa055c2190069025e01a803300b200d401481b91dde00cc34086cb106a1e041cc831f10661bec2908185097604b2014c097005203d401a90f110761bdc05e4097805202ac04b80f5006a2ecc5ee4097826600a407a80ab012e2cdc34c80350dc220ec37b91e5164104d61bb8106812f025c0198034812f00a407a8379006900a60558097026a008c09b813f16861c4c04d8509005248241ee8a05165a0f248e9804f03e2364a09fc137026a025c055813f146e1c4c284802924120f7452690f3144904fe01a8219012e04fc0ab809b026a00d41b083771546519c8908835219a2e2a09fc13708d204d401a8681027e2ee405486230066564c3b88773224223e439b883503621b2402c85c50b8e0ddc2198aa3092a1d0209fc137012e074405580350e26142427f8029004248241ee80b5027e1a446cf80a9151e54d41bb81e9060e094209fcb710ac62e7a09bc0ab012e04d45ee8a2d09fe2ebc0548713004202d46d04135806a56f404b86810156008c59b803324e20f6207ac0ab17e600d407a8c110d0200cc9388ba681eb03d4099c579012d021634786c1070e021207ac0f5006a048e019826a820f0cc426340f596c62aec5d380350c02546c52940ab812e00d4055803301ea041c1298abb174e433441490292b4e2d8caac9304820f02ac07a8c11015603d4952803481eb00d40198097176646cc09087b2817b00d401992c08157003c04bcbc3006a03d404b8b4d148202ac34080bd17c600cc1208995020e0a6c151829f15520cc4aeb8c17086e2e4a083c0351bf2445207ac097006a1a045a68a4115fa0a8412080351bf200cc88a40bd806a182446440ab97f6025c5a68a41048200d401987ea812f025c01a8b9323ca20a4872882f0eba02ac8218bfa81574bc457e915b1552085428692fd17c5025e94a8034812300cc442407d8d32264201ac5d90b9a00d43cb85730a7901de65584c108ce5c0a01ac077001e162401a85670d2e21a403e856b239e14f201ac03500ee1764264809100aa10d403e856b0b9a) (q (ReplayFast.packedGroup 6 0xac000813b0a12270495b96b2800300a40118001004b1a4c3d48095009d00060158029005a000404b88450bee196c30a865506da0a3475187490dfa402440994670e02551c01240978cb6008c35f868d0132004434386ab08d2163c2d386ff07921a7441187e70fda1fbc71f87bb0dfa1c0406381f709721952000c029005600b404b8023013200449bd80010d1a1afc37383df08ee13b423c82b681331a3435f84710a1a182430185e3001203d406491d302ea3da41a48c60812f00a4015949905c2025c28688c10132151443284a70c75026621f80951f4614e41db8506812f06e404b8099012a12f43d84099897a1e8a04bc0112932025c28185450f46471422487ad0fa6149204bc43f1f8d025604c85c70b86172414680a924ba5a84061402d8d6214cc2ca86c4805700a4011802b001e270401688050fc61ac43ef959d058a1f1c347911d0d56163c411880714c605ac4748532805b27040078023256e041408080952412025c01685770f4618ec16e879d025a19042358cbd04ed025e3d4804f051a207a04ac9c1020204140118209012a1ea4027828d015235d204ac9c1256e00b40738576805b185401687d705be154405489ba805b11acace95070f961efc89093da805700a4011802d0056022e0c1865a8057008c0dc802b0aee1ea406a918d02ba1e8c25d92870f961ce489081ab27b604343ce8331190a022c11c402b8372008c194872300561f5c19882a5013217dcaeb850a81271414a4c8fca81172474642402d8e0a1f8c19486b08053000c00b8253005205ac01687050fc61ac42b88532805b00cc129802902d6000c00b82150a1e17f43b688350f02016401c802d03720e6418f81d91b6a017c777402d95be4544577402984a6085400b80f7005a000c287848d0126022c4238095037200a42bb87d70aa2142c05482410c46221c6b98852805306e40eb8029025a0d8cb9b87be805356243bd87cf0051025632d885d02621e3423786548117005c00180330d02075c04a808a8127024c294409580661b2c41988350df61e04014409384b200cc19c8253002e000c30086c9106620d437d87810126075c0144093969223ec04b8b3c8117022c049829f0eee28c4719878c8127279c380903f1539022e51e8845207e2fda033c00303b23b02015c2df0fae22642a840258c120044ae440178496005c0e48367090600940208065005600ec35386a918ca054c621852f00ce021a015ceb9005635ec8e987b91ce2068c712402b834a069c73890c91c49005e00b8025838208542988374802f08541a580170056066c0cc80cd03a2092c00181e90d7e396417c829701161f943fe932b004900ae10a824b2902005c1a58926802f0c4400b8308804b1fc40758dd0802f074410a86bf000607a41a583110a8e07b4658866f0b5a0a0c2a3830d012a0b6c049816d01da047c1c080d102a9000e1288003042a005c99c802502e605bc03084f106d207a435f82e4802f00ac10a802509de000c00b928d00c2002401282610005005ea5386bf029e37fc10e8281010e0cec3528c908007018410a802509e213bc01581e90d7e02f41b0821d03ae1fcc151800304360e040e7824504160f7c33786a50632043410a802509ca583c0f48215004a075c001823d09e21afc8e9850d09de059c129801702ae06ac6b3873320121bdc1a38259009e02a43af8a68817b018435f82150a1a009427784f102ce094c1b480178d1e0bfc00b83cf203e0eba030c169004b0184012802b0c9658f2030c21d03d2018405e8cff052e10c43fe40bd842a1434030802500561acc0fc9389039a36d40f48191017a0a5ca2e84312cca50ac09280b71a0a0c4c6b5813d04f25b2c0038e091cd24e5c13d9416817b07a435f80bd1cb2296c3f940bd8d7e066c0cb8a5b04c90186012802b0d5e1a3c0048db500b2063402fc1852c3100a60dc9239005100960f48025210610c414b402580be07a410a86eb00c2143499582f1004901866ff9339052d017e10a850d27f20c0c02f8c65209602cc0f4889b14b60bf2012c253004a229cab29463203e0b441e084f90d1e08dc0398061067500960128253113657fc030ca5b042a138410e802b03d21afc95b802d0602002468582a30fe60672012c2150a1a00ac0f486bf043a094c0128217017a4adc016800901c6138452d81172bf653bc1d780fd033a064c03040fd84a657ec10b821d03224cac35981cd01f9045e8b587f3052d03f69c48d6b027a1afca2e82db2cca160ca15839504aa02dc68281b91b66359c70580fd04f63a9a07ec279272d038ebac87fd28ba0364995826d0d6502f63fe82150a1a00ac09280bd28ba5d6205eca5b043a07a417e8380804b087410a850d00561ff407183130d66049c0e781f9004a0832030c1d700c217cc27080fd04e100ae0f49605205a5adc01581d7046100ae0f49605205a5adc12995f1187a02ac14b81e92c0a40b49c6821d042a4e3c35f81d7022e105c13680bd0d46053411682fd082a13b40158c74845b0e041168cf30be6138c72c4375837e09b4184423988e612ca081c0f906e6075c123923b0cf24e8c0568089246e070c9c68c7900e60ea41eb802b0472040a00dd08f00350db632a80a90cb50dae28a8d88813b1a3c04e8a0e86d3002402c4367804608520e5c40529bd034606894e710b1) (ReplayFast.packedGroup 6 0x47245ce404d805a01dc0f18b96805b000401682f101220c0a016c0230a520004178802d2d6a312c0de402d804614a400082a10bf200cc09c80d500be034430a80230a5200041788033005a1a043fd8137105e0a243ac8097037a1434b13822920ee29f4ae0804c812f11a404b40d98eb64b7a016c0d1006600b206ac0230a5203441758b85087e024a068c0d1004614a400082a105e200ccb7696b5037a04543508b6902ba0b1c17d960881a300045b581b926da048c53b40cb852a599415140c185020b4c8ee407d863e4b7a03bc07d06e6086403b407d8a520e7403bc07d0db601dcadf85290a7201f4299869b0dc220ec804883d0eba20fc84480c10fc21be421180ca80ef01f4299852b00ee19a406885290372063a068c52b00fa14cc36d80e50ba614d2065c1f701a9030603b807d0db619a40dc8539051a0e2400381611d9d01f603e82ad2c7a030203ec53900fa14ac3e685288193526405d8f8a81830dcc1ab853480fb01dc152837700fa14d41ab961f0a5101f61bb860922b60b8c02c80d10a5101de36d80770a660324065807d026a14aa03ec0c9037a1a64065852900fa021630986dd1cc220ea03ec0c9037a032c34c80770a6601f428f81f91e3a098c060407d80ee14cc01e8501019614a406481bd0db6433c41e883b218a021403e852a810b021429a8853250d032e03b8533055a03240de963d247614d40ab8db10a710326064852b024214d407386e31076431480493db0a52032c36d81571ff9032e09080cb0a69032603b85330102032429481210a6a03441e240c98db60dbc06480f280ef039c06c81bd024214d417880772069036617880e7206a20f43ae92fd0a56151407185350de200d429480d1054215ec06c40e38db6441420880e30a51039e30f854481c70bc441e883b0eba431497e94092e3e14aa03bc077037a20ec86296c90a89036641d9009107e1fdc41e85330d360ddc98785290542034408c909b29f2140411e93cc80ef20ec862883d0eba20fc47c85330d36132403b852b25d2151420880d9078610cc0d4956a81b314cc34d883d0eba4ba408684b508ce368a03bc83b0a8a11ac86284d50a661a6c2088b4b00ee214a06ac2170a3d034619e803304c60354068853301b23a1c28f84f70a7103662999517107e1fdc17095610a71034601980d50a66545c421878110821bec41d883d0d360a8419e82630d1e163c25685010a921a1408c954f037a14d435581210976034206ac33d04c61a3c019836125620cc40ed81f305c214047aa856111861f6a068c58f0d1e04ac0dc86ad0a4a0c7c318931c819755ac2a240c982ca093412b40c798ea021a061c5ef0492091429f40bd870e32041c440bb841e0aa204ec2bf07c5026e04e946881330bc400040978cd23104569405f8006017c224843f0a8a0004019800300be112421f85450bf21b3c340882f2252008c85f82a124a6058c90282c304063a8202fc003055217e401190bf00be1a0404b8ea1064e1b244178829106a1d64814878100024c1462583212676055c04c839703b6589c144804c812f017c00182a90bf2008c85f8453006600041508c4b02be026202fc003004642fc04b8471046a143475084f50d12055c02f8449087e15142fc9212812f000c01190bf012e0aa4340809908d240c40004099975a06f204bc003004642fc0088449087e0b0c2a284bd08d25bbc3408ced105e067c000405f9d420a7c15483270d125a9201bc1bf03820dd4089826d0a7606840434035802e13fc2bc83871f2100a60148169162214b4014816f09de1424360817300b200247c8827f070900a658885310a5a00d40148036806b2c442968531006a00de01b805f07960da201bcb110a5a14c428492b723363e4201acb110a5a14c400f8401121500a690c955f2e2d007eab2946309f1003e26284c3088200d2000c097003e003c0008033005217e401180991d6a20c441a908911f21fdc3c0809b051a546c01b95e52dae06e40da8b2911ee08fc59e409b8046013c01980991d6a20a481493db012628c421f8a1e8133008c04c4097803e003c00080290046025c04cc09914da013c04a8a6881333a8401985f903d600cc4f3802d13c1025e0148001001e00cc75a8829205220c43fb80230bf2025c04c90bf2a363dba04cc0232bca18dc02785d10685025e04b858f0c625264011828d009e17e4341921300663ad441a8781105e1d6404d8011028a11c404c409b80661aac33680990a1a1acc428831f034a0e6204cc157051213d427d804d03b60b241c98ee3031a04ba04bc03700663ad4414902910621fdc01185f9009e0d0c2e88f6f0c6500fe1db841e805b06e4015c5f9007d007e0918000801f00a400080230d7e003c4e0821900565acc00f868f059e1aac357895d0cf60c7c11d802d101e21e406980fb0ff900b601981b307321df437b80cb077605aa00fc0290046000401596b31382003c0198065003e06cc1cc86770ef9007e104880f005a007c2558858803f08243fe80cd28d6066400f831b021500b61798124805708644e0800f03a2008c95b835f020a0714015802d101e025c42c932b03961aca04bc0d910b100b64e08101000e0d7400781b3037e0704ade80330d6a28a44f2829f120a3ad43be882f07320fd418f80bb059500ae04d850902e60c72000c0290046)))) (q (q (ReplayFast.packedGroup 6 0x8aa003c00f000e00342c784ad00025b4c41f83770022005600086db2b7d00463fb917b0fd21ea495190ed2e6221ca006c00f0002001c2c784ad02d6267c285915b0832141c14682410ec6140a003c0012da620fc3fb8007051a003c36c863a800f000464e85fb001d000600080230055000600381230001001e0008011086a00b400a8055000e003436186f1261e220c04d808d0239001e1bb8059000e37f41c886a920ad00b600a8001001e003401482a711064c3c449815720363a5c40e40158da2004421f85a08023005400880010212003200ac0110da20004007800d1dc20dc44414011801e00042fd800d0de2220c82187c70fee579431c40018086000400a8011054201442fc8033005a1a0c9b5951b120a0c849b692132a5e20bc3ad877d04e606d40db81a30ba2090c3ac839700620bdc9748e41051e011434f873b04023a543a1800f088e1bd2016c00105e200b4b5a96ed00ca0a8434095bd256a036454a402d806617e400082a1001e1b3c4188829106a422481487812b06426c1a285d10bae279c01985f90d9e20d43c088330df620c43fb87930372112421091a52bea149c3198425083e0c94148858f07e60ec40588f17007e22a2012c6a108d200b2008c04300020bc400a80570e4e009409d96b50e461ea40088729069e4bf43b087bb24c2079c5024025804a015e019800105e2013c1c08617051a39ac0e88ef90b75010e028801500ae29d40218b3126d620c43fb88f90f261bdc48889150bf2454444181211676044400785f9087610342a990ed084a0cac03d828f055d015e02885f90086005403f8057117e22ec34097412b7a20c4441879311f21fdc27f8a93001e10ec206855321da00a47778425065601ec14781b5055d015e02885f9002a01fc341829f2416055c0ae8883002a01fc021805109fe00a402b805b019a1fd202dc043005213fc0cc9081063633fc79b895a80af4dac41787590d06076c16680ff04ce0862028c0150019010e00a804300190126ade8b508087003c00a807f0bf2010c0dc84491055010e5a8868110f6291200ac0910046003c00a82ad0c7258f44418cb30b41005600785fb004600542bc86d10372112429187d50fee0124305904103c24fc200ac5590d2a003c4418015057a08bc30d40418a320104b6e800f0b4218bc02084bb001a0144901861b044a2072020c62f0b42003c00684bd2406014440e861b040e242a006c02b001a0104021800f0892146402b81b91f8e0acc7744057897a18ba026c68f02f1010e007800d089214640158043037252647728f8b070a182403f938700b1010e015800d001e18743e0856c80830104006802b036612ec00784490bf6168429387d50f261fdc02494cd1d1a1b62020c00d0a3200ac020821300860134304807f00b1013628c84cb042612ec00784490ada015c40e92b30a0a01e41498fca808700ac020800d0a32132c10984bb001e11243c8805900fe0ae402186a90ea212b405b80a1103a57c402483b70f5e3b5c6928fb300d206ec2cd85988087084c02c80431bfa0b641c58e008083010400685190056013402c807f065e114478e404d8056003400784490c3a17ec1bb8559081618e2024c793103a5afc2d0404180561a54007800d089218bc25e93d924a5003601581e1001900b671f8ac6801b00ac368800f001a00b409084c9256e0b9a016c02b0da2003409086950b42003c21d802b0c3a0a842b695e70eee1f1c3c991931b7620741d8923500fd0036007802b001a18741c5802c801b00ac317861d0d76206c3c8800f0bf60bc431c82410082168413a840d0aa61e643d090091ff21bf42a6854f0cc649741439087266a056c0ac800c8083090435d89210b4100b635d8639048217ec2d08275081a10ec2a987991ff2334c2188c5c805702640244019881a103c2bb400f80ee003c32e800105e2013402d801900820d5200cc00f005619a4026852900ee1974000802d05e200640de91a50efa4024926962b10a5016e0268529005a003c03b865d0002000c29a8853249a1dcc3e49286809b0dcc00780770cba00ac00082f1009a0d540118061005a19a40dc81d900ce11d47a7404d80ee003c32e8023005a00ac33481b9003206f4347836f054e016c137828100cd00b600780770cba00640de802d0a5214e401586690a8a02a4026835b093d013600780770cba00b42948023005601841a8836100020bc433481b906aa091c05f80ad211e07640658d631af606842e5402d801e00b429c4041801e00ac33480770cba06e400c81bd01765264049850d028208a40fd8ee2805b003c03b865d005619a40dc8545012a5cdc0018534803301dc007865d0056006401185290cd20004127853500be0bc408a81b9091a52647de4019801e00ac33480770cba000c29a8001049e14a4129821d0a0204a4295836f008201d400c912b018100ae00780770cba005c01196ed0a52214c29a800105e20a84b5a81bd002211b435082c7248219f43ad807d0d5d003e00780910a51003e016803300ee003cadb8b8e801f00b403b800f006a1a0443d8a1a801f003c02681bc801f00b403b893d127e00ccade8b8f02422e5c0dc92c1106620d437d878107320c7c5ba800f0a4217f425d8096801f06e401992c1106a1e041cd839910661bec414902900561484007882a812f) (q (ReplayFast.packedGroup 6 0xfc5a882410086306c33f85fd005254bc5804029800200a400c8c1b0bfa546c5564043803200041b28aad001e1a0c14f86012ced00fe00081e5003900de000803703ca00cc0eb801d007e2d2410383bd0b0d00fe3b688291fe243845944037806621ac300800e806300540198031009e00dc13589e6806f00642278a44806300040168a3f03ca0074003402d8032001c016803101ca013a018c019005a00545229197147a1a5c30c80010b2e0a744f3402d8032001c0728015001e0064300854b00661a0486690d310522d44b2a8bc68057075c134823104360fdca2e8298800707fc34682230c06000c3564015800e005434980238032039200ec0f905f9005600c86d10caa188400380010482005438282a121aa1dd4011883f107a1bfc844875d042e07dc00e40158032090419e86d1000200a442e80150e021dc443786970dfe09a432d80190da2003c1d1821f2d262112014c60905c5009e14d85dc804707f415086210482433c3ba883f107a42243ae801c800f000401180050032001c368804917fd001e0138681000e2ecc59e8cbb05c62bba013c0190f1a1a1c349910504b6057438287012d1a041c1b091808047008c01380050115009e0138005000f001c5d9844f1679009e340800517662cf465d8aef008e0ddc06190d3065e07bc0568bf904fa0172011c0190da22ffcade800516a1001e42e8a9d078a29b2001c06302a6000400186a9000e021c353915919f233fa003c153000d000e0a98003000f100c24484d30a5e3f5a001c0270002018c001802302f605fc0c0830f018a001c00740278002054c1ff84d3007a57c2011c0010d52021c11b86a702a6003c69580d7013e09740be81770efe429401180590a2202ac070800880471bcc002401b83f209a411883f704bd0066000800381320c0c00080030009005e695800e802307041ba400d938a085a003cfb11a5a10747e640058002001c0068017010200dc002824700020dcc0568089024e02cc1c48eca801b001c123800106e602b40eb800d042a02fc0f48253001e032c1a9822728ee0044081817102ea34aa008c00d000207a405f824706e602b4065835303ae089c1299477000e0224008909721560764b0c4011801a00041238373015a075c00d81d910b10036003824700020dcc05695df0cde144c0068ffd03aa46e43258c8f004e3622006c001048e0dcc0568089212e4e34123800106e602b405983891b11001e123800106e602b404486c3055a4bc491d80b3001a0e840038011271a00643c184cb039e068470e845d018d006628a8f591869004600080ad00221442003c001001a091c1b980ad055a48ec05992f12a520cd400340118d6609b40e6811a801b0ab41b992f1048e02b401b800b038e003435983e1069a07c4176400d848e0dcc056800b038e0204156808902263d641198318801707342678308800f0e840e1851305e900060008053001e002c00380190012004400096d310861e0441d9009107a1d7441f87f711f217ec00680230ab6203440887df0d62201418b90ed10be58841da828f078e090c0ac80a68047008c3ce85950f7d008e97e84df0e51003600580190022000436d838500190066005800100225b4c41e875d107e23e4003857902d2003c14287010e0a1a6c974810d0176526432d8e830146154a005c00100225b4c41e875d107e1fdc47c80070c26006424680290fc6154441c88370aee1a6cba692e9021e003c2ca80a521da1b6442f828f00150066000800700225b4c41e875d00321f8c42684810aa100664cf800e8023008c014802b0e46001c2a8836300020044b6988430f0220fc47c883b20120ed42bb8019006213243fb802c806306942a9800e805b0e6418f86b30b1e1b640074019805200ac01187230002001c2a8836300225b4c4218781107640243c6801900b206e42c78213125e0e62015c00100225b4c42187811076402441e8759107e1fdc47c8023000e00240908059042600ac0dc8399063e003c98a93ce805704842468613002a1a4c380873d0e8e196c1da834101ba003c05d94990db20294876902b1f8d00a6007899f0001008e000800f133e003c156963d0fae16542bb401180020044156963d2476003c0ab80230b2a267c2bb40238f6203a43eb4019878a0d0c3c685770b920f52008c001000e00442c786130dc620fc3fb800f0db21e743d487a30d32021200ac70106861a4a008c001000e004400480150e4e15542a8815d01d2003a00ac007002200040048363002a1ca2008c00700021b6c35b801100320a341c396d3107a20ec42190090f021dacb6b83970e5206e418f86990d261ab433e868d062a52cc83d8419290211a42a4888910320d2c15d8f028033000400380110f62199c0274015801e3a944cf87228023184c393855521720c1441d8843211240243c095830f7d001e00a8011000d005600382a506ee1a3c0008613002a1824371883f0fee0cc48e886ad0b1e003c17086d9193a140c09f8576802b000436d8377000e041c1528377261e456c24b92e7011e03cc0bd816f0266145c61a401186ee07bc02c802f010606c419b80db03b9003609080c8800f004400380010db600541c2800f001a17dc2a496d3107e0ddc30986b700321fe402c8083067e39ea008c0010db600541c28377019213fc01481210106) (ReplayFast.packedGroup 5 0x3b3a009c00b000e014c0098015003205cc0c68189003e0cb400b4019800e014c23886c10006016419180192c7a02e4156805f005d006600081cf0b960ab46854015800606e4011805a8017002c00181b9000e014c42586e31082210c37d8781002a0d8400c805b00920c8c017806b22550066000816900ce48e4185401580b20e6418f815080270004238868d03fe0a2c11186ad0072129403180650106135c3fe400b80160036011800480170004005800d00ae00dc02280150642004c040803f00c20092009c0010056002c022803123da010a006c001001600641bb868f03ae0034a9a81d31da60794009801a801b0004005804f00860114006821124ae00c200cc2a72c7a0012005c001001e00a40168041007e002c0018fb90062079400e801880170004020803f005a013401883c9001e00f402883b7005215e400583c107b601247c1404d8002079410282f9022607e4184403d800200f2020c043005a00a40908003001e10e492a879911f21e3c3ea96bf00a2147400084bb044500a60148005006d00a6014846b067a010400a8057053e3122020c00f000200a4020803f081e579c3e3917b0f26030c0eb829d06ee461c02840418082000c0008029007a013400788e900a1010601484bd037246b4016401980320102026c0190099019e00c825680cb006405e40618032121a02fc0190711017600c81de80b7006440b4057803201fa02ac019297d014e00c851480a3006440e404f80320e0a024c019070d011e00c8512808b006434a4043803218e201fc0190c5d00de00c861c8063006430d402d80321682014c0190ad9005600c8558800f3f5c0038175002a0b540038fd7031a061c0ba818b210624ac31e401580523f5c000802d02ea254c0a182b10a0a005427d402d9fae14140148fd71f26000c2db800122b2051c00a80f118f602740c0946900623dfa014c029005900c600c8505074211c40ef8008805b00b40008037074a00c201bd45d005a3f5c8ac803f0cda12c41fb845d01be00da01fc6af197e05246638504806f0004336868f096200dc2ef821b221500de7eb8505196e13ec1d08368806336a415a8d5e805b0cb40168fd70a0a00c4336964d28d61e7a018c0191fae1414a2e802d005200048ac803105ae0dac1d084e9066500c606982aa805b00a400082e9005a01bc03981cd015e4bd4359932b0cd500b6a2e82e929a600a497a866b26561acc9348e6280535454003402780320e1c0ee40158d8219b42388cf8800f45f4001c019006200b400a8007000200a400180e51409000e00c8c21006621ac2fe8c15004e000a014c019006200540198007006e))) (q (ReplayFast.packedGroup 3 0x2d2001c001002e09b4004800b000e014c007860100060d840a88019086a351200cc001029633fc11b82ef0166077200bc0010012000c005800700a6003c039807128ba1334321975904460f040198059032a268c0d181a50582012c07782ef210603ac7b040098002004c00380530032005c0e1904b191e4e3403981430d6619bc65481f9221601540c680592c7a002200bc00100260cb400580db0562005c02a4019800e014c00984710d821a3c445806b00ba323c65f8358802f063410c401580923e42005c00b0027011c003400b8002000c360800700a606e4238800b00261a3c304806b00ba32fc13680cf06b2) (q (ReplayFast.packedGroup 2 0x441f04007800613440008003037e0f8401d8309000e160c1a58e62800f000c00083e100760c242c182208007001c009800309ca05a400a4003800e014c00984710d820024001868f111601ac02e8cbf1a5d000e00080090016001c029803300b200e4001822300da00340d780a1004e2bd418381f50042) (ReplayFast.packedGroup 1 0x40018035000600040038009000a0c3c00a40098002000c1848009035a09b2004c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34169 : (runProg 6 (evenMask 217) (s34169,get4 s34169 0) p34169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h87 h96 h102 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34169 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5228 u87 87),Z940,Z940⟩,⟨(R u68 Z1860 68),Z5823,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7191,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4250 u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1151 u31 31),(R Z5358 u102 102),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6262,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7385 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4400,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨(R u78 Z2384 78),Z6725,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3351,(R (R Z7530 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z688 78),Z4641,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5678 u102 102),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2639,(R Z6997 u46 46),Z2639,Z2639⟩,⟨Z3619,(R (R Z7768 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R (R Z5261 u87 87) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1946 u46 46),Z5846,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7235 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4285,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1248 57),Z5392,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R (R Z6346 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 Z3015 57),Z7417,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4481 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1395 32),(R Z5528 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z6855 u31 31) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R (R Z7617 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z704 78),Z4672,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1680,(R Z5700 u102 102),Z1680,Z1680⟩,⟨(R Z2691 u60 60),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3688,(R Z7804 u46 46),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5294 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2039,Z5982,Z2039,Z2039⟩,⟨Z2898,(R Z7275 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z5423,Z1299,Z1299⟩,⟨Z2249,(R (R Z6492 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7449 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4512 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1464,Z5561,Z1464,Z1464⟩,⟨(R Z2503 u128 128),Z6911,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3495,(R (R Z7677 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z799 78),Z4706,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5733 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2715,Z7087,Z2715,Z2715⟩,⟨Z3733,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4212 u87 87) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1116 86),Z5322,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6078,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u57 Z2926 57),Z7301,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z384,Z4366,Z384,Z384⟩,⟨Z1330,(R Z5458 u103 103),Z1330,Z1330⟩,⟨Z2322,(R (R Z6650 u64 64) u128 128),Z2322,Z2322⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7475 u46 46),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4552 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1500,Z5582,Z1500,Z1500⟩,⟨Z2582,Z6940,Z2582,Z2582⟩,⟨Z3578,(R (R Z7726 u64 64) u128 128),Z3578,Z3578⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5197 u87 87) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1822 4),Z5795,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u87 87),(R Z5233 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1865,Z5828,Z1865,Z1865⟩,⟨(R u117 Z2784 117),Z7196,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z5365 u103 103),Z1182,Z1182⟩,⟨(R (R u42 Z2161 42) u46 46),Z6294,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4408,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1373,Z5498,Z1373,Z1373⟩,⟨Z2430,(R (R Z6763 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3357,(R (R Z7545 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z692 78),Z4647,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5682 u102 102),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R Z2661 u123 123),(R (R Z7006 u31 31) u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3649,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5277 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1950 u46 46),Z5855,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4291,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),Z5399,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z6370,Z2226,Z2226⟩,⟨(R u124 Z3098 124),Z7423,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z546,(R Z4489 u102 102),Z546,Z546⟩,⟨(R u32 Z1406 32),(R Z5535 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2481,(R (R Z6873 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3427,Z7633,Z3427,Z3427⟩⟩,⟨⟨(R u15 Z716 15),Z4685,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),(R Z5707 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2697 124),Z7038,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3914,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5301 u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2044,(R Z6014 u46 46),Z2044,Z2044⟩,⟨(R Z2907 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4337,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,Z5429,Z1310,Z1310⟩,⟨(R u124 Z2274 124),(R Z6534 u31 31),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3180 u64 64),(R Z7455 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4523 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z5566,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6920,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3538,(R (R Z7687 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z817 1),Z4716,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,(R Z5739 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z7108,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3739,(R (R Z7837 u46 46) u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4224 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1121 86),(R Z5329 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6100 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2931 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4377 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z5475,Z1337,Z1337⟩,⟨Z2328,Z6666,Z2328,Z2328⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4604,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1513 32),(R (R Z5655 u102 102) u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2601,(R (R Z6958 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3586,(R (R Z7738 u31 31) u47 47),Z3586,Z3586⟩⟩,⟨⟨(R u86 Z895 86),(R Z5202 u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1831 4),Z5803,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R (R Z5250 u87 87) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1885 53),Z5834,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4272 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),(R Z5371 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,Z6310,Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z7398,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4417,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨(R Z2450 u79 79),(R Z6790 u47 47),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z696 78),Z4653,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1620 32),(R Z5687 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2667,(R (R Z7015 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3674,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5285 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2002 u47 47),Z5862,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2878,(R Z7259 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4298,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2236 u123 123),Z6422,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7433 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4496 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1424 124),(R Z5541 u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2487,(R Z6892 u31 31),Z2487,Z2487⟩,⟨Z3460,(R (R Z7642 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4691,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1712,(R Z5723 u103 103),Z1712,Z1712⟩,⟨(R u124 Z2701 124),(R (R Z7067 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3713,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4190 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1104 86),(R Z5308 u87 87),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2052,Z6033,Z2052,Z2052⟩,⟨(R Z2911 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4352,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R Z5446 u102 102),Z1316,Z1316⟩,⟨(R u124 Z2287 124),(R (R Z6568 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3205 u128 128),Z7461,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4532 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z5571,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6925,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R (R Z7696 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z845 65),Z4720,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R Z5745 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R Z7124 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3759,(R (R Z7843 u46 46) u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4232 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1125 86),Z5336,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2121 121),Z6146,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z7349 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4388,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨Z2336,(R (R Z6686 u64 64) u128 128),Z2336,Z2336⟩,⟨Z3317,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z680 78),Z4620,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1533,(R (R Z5659 u102 102) u103 103),Z1533,Z1533⟩,⟨Z2608,(R (R Z6970 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3594,(R (R Z7747 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u86 Z903 86),(R Z5214 u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1837 4),Z5812,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7176,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z5256 u87 87) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨(R u53 Z2817 53),(R Z7224 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4281,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5388,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2212 u47 47),Z6330,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z523,(R (R Z4472 u102 102) u103 103),Z523,Z523⟩,⟨(R Z1391 u123 123),(R Z5524 u102 102),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2454,(R Z6825 u46 46),Z2454,Z2454⟩,⟨Z3388,(R (R Z7587 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z700 78),Z4665,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5694 u102 102),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2678,(R Z7024 u47 47),Z2678,Z2678⟩,⟨Z3682,(R Z7800 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5290 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨Z2891,Z7266,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z335 4),Z4308,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5413,Z1288,Z1288⟩,⟨(R Z2241 u123 123),Z6454,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4506 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),Z5557,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2495,Z6907,Z2495,Z2495⟩,⟨Z3467,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4696,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1741,(R Z5728 u103 103),Z1741,Z1741⟩,⟨(R u124 Z2706 124),Z7077,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3721,(R Z7823 u46 46),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4200 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1110 86),(R Z5316 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2076,Z6050,Z2076,Z2076⟩,⟨(R u57 Z2918 57),Z7295,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4356,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R Z5452 u102 102),Z1325,Z1325⟩,⟨(R (R Z2318 u46 46) u47 47),Z6606,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3209,Z7468,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z611 15),(R Z4540 u103 103),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1496,Z5576,Z1496,Z1496⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,⟨Z3566,(R Z7708 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z859,Z4732,Z859,Z859⟩,⟨Z1815,Z5790,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3763,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z175,(R Z4240 u87 87),Z175,Z175⟩,⟨Z1130,(R Z5354 u102 102),Z1130,Z1130⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R (R Z7367 u31 31) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4394,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u31 31),Z5487,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2346,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2346,Z2346⟩,⟨Z3333,Z7501,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z684 78),Z4628,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u86 Z1544 86),(R Z5673 u102 102),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2623,(R (R Z6981 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3613,(R Z7760 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z924,(R (R Z5223 u87 87) u102 102),Z924,Z924⟩,⟨(R u68 Z1853 68),Z5818,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7182,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3808,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R Z5229 u87 87),Z941,Z941⟩,⟨(R u68 Z1862 68),Z5824,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),Z7192,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4252 u87 87),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1153 u31 31),(R Z5359 u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6270,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4402,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R u78 Z2390 78),(R (R Z6730 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3352,(R (R Z7535 u31 31) u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z689 78),Z4643,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5679 u102 102),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2646,(R Z6998 u47 47),Z2646,Z2646⟩,⟨Z3620,(R Z7769 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z5263 u87 87) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,Z5848,Z1947,Z1947⟩,⟨(R u53 Z2822 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,Z4286,Z281,Z281⟩,⟨(R u57 Z1253 57),Z5393,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R u124 Z3092 124),(R Z7420 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z543,(R Z4484 u102 102),Z543,Z543⟩,⟨(R u32 Z1399 32),(R Z5530 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6859 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R (R Z7622 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z706 15),Z4673,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),(R Z5701 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u60 60),(R Z7034 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3690,(R Z7805 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5296 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2040,Z5998,Z2040,Z2040⟩,⟨Z2901,(R (R Z7277 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z346 4),Z4314,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5424,Z1300,Z1300⟩,⟨(R u42 Z2253 42),Z6494,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7450 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4517 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1469 u31 31),Z5562,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2504 u128 128),(R Z6913 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3498,(R (R Z7681 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4708,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,(R Z5734 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3735,(R (R Z7832 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4220 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1117 86),Z5323,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2081 u103 103),(R Z6086 u46 46),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2927 57),(R Z7303 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,(R Z4373 u102 102),Z387,Z387⟩,⟨Z1331,(R Z5460 u103 103),Z1331,Z1331⟩,⟨Z2323,Z6654,Z2323,Z2323⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7476 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4592,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1501 32),Z5583,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2583,(R Z6942 u46 46),Z2583,Z2583⟩,⟨Z3579,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z887 u22 22),(R Z5199 u87 87),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1825 4),Z5798,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z7148 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u87 87),(R Z5234 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7197,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4266 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1187 32),(R Z5366 u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u42 Z2162 42) u46 46),Z6298,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7395 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4413,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,Z5499,Z1375,Z1375⟩,⟨Z2433,Z6781,Z2433,Z2433⟩,⟨Z3359,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z693 78),Z4648,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5683 u102 102),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2663 u123 123),(R (R (R Z7008 u31 31) u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3651,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5278 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z5856,Z1984,Z1984⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7253 u46 46),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z304,Z4293,Z304,Z304⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,(R Z6386 u46 46),Z2228,Z2228⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7428,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4490 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),(R Z5537 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2482,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2482,Z2482⟩,⟨Z3430,(R Z7634 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4686,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u65 Z1700 65),(R Z5717 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,Z7042,Z2698,Z2698⟩,⟨Z3708,(R (R Z7811 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3926 u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5302 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2045,(R Z6018 u47 47),Z2045,Z2045⟩,⟨Z2908,(R (R Z7286 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),Z4344,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z5430,Z1311,Z1311⟩,⟨(R u124 Z2276 124),(R Z6554 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7457 u31 31) u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4524 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1473 u31 31),Z5567,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6922,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3539,(R Z7688 u31 31),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z823 1),Z4717,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5741 u103 103),Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3741,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4226 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1122 86),Z5332,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6114,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2932 121),(R Z7339 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4378 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z5477,Z1338,Z1338⟩,⟨Z2330,(R (R Z6670 u64 64) u128 128),Z2330,Z2330⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7483 u46 46) u47 47),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z645,Z4608,Z645,Z645⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5656 u102 102) u103 103),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2602,Z6964,Z2602,Z2602⟩,⟨Z3589,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u86 Z897 86),(R Z5204 u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1833 4),Z5806,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R (R Z5251 u87 87) u102 102),Z970,Z970⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R Z7218 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4277,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1205 u22 22),(R Z5372 u103 103),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2199,Z6318,Z2199,Z2199⟩,⟨(R u121 Z2979 121),Z7399,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4418,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6792 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3376,(R (R Z7577 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z697 78),Z4656,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1623 32),(R Z5689 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2669,(R Z7019 u47 47),Z2669,Z2669⟩,⟨Z3675,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5286 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2003 u47 47),Z5864,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2880 u64 64),(R (R Z7261 u31 31) u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4300,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1279 121),Z5407,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u123 123),Z6442,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7435 u31 31),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4497 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1429 124),Z5551,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2489,(R (R Z6900 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3462,Z7646,Z3462,Z3462⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u42 Z1717 42),(R Z5725 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u124 Z2703 124),Z7070,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3716,(R (R Z7817 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4196 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),(R Z5309 u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2053,Z6034,Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R Z7290 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4353,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R Z5447 u102 102),Z1317,Z1317⟩,⟨(R Z2290 u106 106),(R Z6577 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3206 u128 128),Z7462,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4533 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z5572,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,(R Z7699 u31 31),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),Z4729,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5748 u103 103),Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3760,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4234 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1126 86),Z5338,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2123 121),(R Z6154 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4389,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,Z5483,Z1349,Z1349⟩,⟨Z2342,(R Z6694 u46 46),Z2342,Z2342⟩,⟨Z3319,(R (R Z7488 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z681 78),Z4621,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5661 u102 102) u103 103),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2609,Z6975,Z2609,Z2609⟩,⟨Z3595,(R (R Z7753 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u86 Z908 86),(R Z5216 u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1838 4),Z5813,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),Z7178,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R Z5257 u87 87) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1936,Z5842,Z1936,Z1936⟩,⟨(R u53 Z2818 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4282,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,Z5389,Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R Z6334 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3012 57),Z7411,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z529,(R Z4477 u102 102),Z529,Z529⟩,⟨(R Z1392 u123 123),(R Z5525 u102 102),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2472,(R (R Z6828 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3412,(R (R Z7596 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z701 78),Z4667,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5696 u102 102),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2679,(R (R Z7026 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3683,Z7801,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5291 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,Z5954,Z2033,Z2033⟩,⟨Z2892,(R Z7268 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),Z4309,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,Z5414,Z1290,Z1290⟩,⟨Z2242,(R Z6478 u46 46),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7441 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4508 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),Z5558,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2498,(R Z6908 u31 31),Z2498,Z2498⟩,⟨Z3488,(R (R Z7666 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z777 32),Z4701,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5730 u103 103),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u124 Z2707 124),(R Z7078 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3722,(R (R Z7826 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4206 u87 87) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1113 86),Z5318,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6054,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z2920 57),Z7297,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4361,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R Z5453 u102 102),Z1326,Z1326⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6614 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3211,(R Z7470 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z613 15),(R Z4545 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1497,Z5577,Z1497,Z1497⟩,⟨Z2573,Z6936,Z2573,Z2573⟩,⟨Z3574,(R (R Z7711 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z864,(R Z5193 u87 87),Z864,Z864⟩,⟨(R Z1816 u103 103),Z5791,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2737 117),(R Z7138 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3775,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4245 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R Z5355 u102 102),Z1135,Z1135⟩,⟨(R Z2131 u106 106),(R Z6218 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R (R Z7369 u31 31) u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z4395,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u31 31),Z5488,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2347,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2347,Z2347⟩,⟨Z3337,Z7502,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z685 78),Z4629,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1545 78),(R Z5674 u102 102),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2633,(R Z6988 u46 46),Z2633,Z2633⟩,⟨Z3614,(R (R Z7762 u64 64) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z926,(R (R Z5224 u87 87) u103 103),Z926,Z926⟩,⟨(R u68 Z1854 68),Z5819,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R Z7184 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,(R Z5230 u87 87),Z952,Z952⟩,⟨(R u68 Z1863 68),Z5826,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),(R Z7193 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4254,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1154 u31 31),(R Z5361 u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z6278 u46 46),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4405,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,Z5495,Z1370,Z1370⟩,⟨(R (R Z2395 u102 102) u106 106),Z6740,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3353,(R (R Z7536 u31 31) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z690 78),Z4644,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5680 u102 102),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2649,(R (R Z7000 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3627,(R (R Z7773 u31 31) u47 47),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z5264 u87 87) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1948 u46 46),Z5849,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2833 117),(R Z7244 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4288,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1265 121),Z5395,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R u124 Z3093 124),Z7421,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4485 u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1400 32),(R Z5531 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6862 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3422,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z707 15),Z4674,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),(R Z5703 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2693,Z2693⟩,⟨Z3691,Z7806,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3906 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5297 u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨Z2904,(R Z7279 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),(R Z4328 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5425,Z1302,Z1302⟩,⟨(R u42 Z2255 42),(R Z6518 u46 46),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3158,(R (R Z7452 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R Z4520 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1470 u31 31),Z5564,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2505 u128 128),(R Z6914 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3505,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z811,Z4713,Z811,Z811⟩,⟨Z1770,(R Z5736 u103 103),Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R Z7098 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3737,Z7835,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4221 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1118 86),Z5325,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2082 u102 102),Z6094,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2928 57),(R Z7304 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4374 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5462 u103 103),Z1335,Z1335⟩,⟨Z2325,(R Z6658 u46 46),Z2325,Z2325⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7478 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u78 Z633 78),Z4598,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1504 32),Z5586,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2584,(R Z6943 u47 47),Z2584,Z2584⟩,⟨Z3581,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R Z889 u22 22),(R Z5200 u87 87),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u4 Z1827 4),Z5800,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R (R (R Z5247 u87 87) u102 102) u103 103),Z967,Z967⟩,⟨(R u53 Z1874 53),Z5831,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7198 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4268 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),(R Z5367 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z493,Z4414,Z493,Z493⟩,⟨Z1378,Z5501,Z1378,Z1378⟩,⟨Z2439,Z6787,Z2439,Z2439⟩,⟨Z3372,Z7567,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z694 78),Z4650,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1617 32),(R Z5685 u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2665 u123 123),Z7010,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3671,(R (R Z7788 u31 31) u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u68 Z1004 68),(R Z5281 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u47 47),Z5858,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2859,(R Z7254 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4294,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1274 121),Z5402,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z6394,Z2230,Z2230⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R Z7430 u46 46),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4492 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1422,(R Z5538 u103 103),Z1422,Z1422⟩,⟨Z2484,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2484,Z2484⟩,⟨Z3433,Z7637,Z3433,Z3433⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4688,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u65 Z1703 65),(R Z5718 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,Z7048,Z2699,Z2699⟩,⟨Z3710,(R (R Z7812 u46 46) u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3942,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5303 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,(R (R Z6026 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z2909 u128 128),(R (R Z7287 u46 46) u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4346,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,(R (R Z5443 u102 102) u103 103),Z1313,Z1313⟩,⟨(R u124 Z2278 124),Z6562,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3183 u46 46),(R (R Z7458 u31 31) u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4528 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,Z5568,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6923 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3540,Z7691,Z3540,Z3540⟩⟩,⟨⟨(R u1 Z825 1),Z4718,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1789,(R Z5742 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2727 53),Z7118,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3756,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4228 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1123 86),Z5333,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z7340 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z5479,Z1339,Z1339⟩,⟨Z2332,(R Z6673 u46 46),Z2332,Z2332⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7484 u46 46),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4613,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u86 Z1531 86),(R (R Z5657 u102 102) u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2606,(R Z6967 u46 46),Z2606,Z2606⟩,⟨Z3591,(R Z7744 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z899,(R Z5206 u87 87),Z899,Z899⟩,⟨(R u4 Z1834 4),Z5807,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R (R Z5253 u87 87) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z5838,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z7220,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4278,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1221 86),Z5382,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2209,Z6322,Z2209,Z2209⟩,⟨(R u121 Z2981 121),Z7405,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4419,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1389 u123 123),(R (R Z5521 u102 102) u103 103),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6805 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3380,(R Z7579 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z698 78),Z4659,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5691 u102 102),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2670,(R (R Z7021 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3677,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5287 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,Z5865,Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R (R Z7262 u31 31) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4305,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1280 121),Z5408,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u123 123),(R (R Z6446 u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7438,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4498 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1430 124),Z5554,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2491,Z6902,Z2491,Z2491⟩,⟨Z3464,(R (R Z7651 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4693,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z1723 42),(R Z5726 u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2704,Z7071,Z2704,Z2704⟩,⟨Z3718,(R Z7820 u47 47),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4197 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1107 86),(R Z5312 u87 87),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2055,Z6042,Z2055,Z2055⟩,⟨(R u57 Z2916 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4354,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1320,(R Z5448 u102 102),Z1320,Z1320⟩,⟨Z2295,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2295,Z2295⟩,⟨(R Z3207 u128 128),(R Z7464 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z595,(R Z4536 u103 103),Z595,Z595⟩,⟨Z1487,Z5573,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6928 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3548,(R (R Z7702 u31 31) u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),Z4730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u103 103),(R Z5749 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2732 53),(R Z7133 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3761,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4236 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1127 86),Z5339,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2125 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z5484,Z1355,Z1355⟩,⟨Z2344,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2344,Z2344⟩,⟨Z3325,(R Z7492 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z682 78),Z4624,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1536 78),(R (R Z5662 u102 102) u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2610,(R Z6978 u46 46),Z2610,Z2610⟩,⟨Z3596,(R (R Z7758 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z914,(R Z5218 u87 87),Z914,Z914⟩,⟨(R u68 Z1848 68),Z5816,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z7179 u31 31),Z2753,Z2753⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R Z5259 u87 87) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z5843,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z7229 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4283,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1239 57),Z5390,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,(R Z6338 u47 47),Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z7412,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z535,(R Z4479 u102 102),Z535,Z535⟩,⟨(R Z1393 u123 123),(R Z5526 u102 102),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6838 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3413,(R Z7597 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z702 78),Z4668,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5697 u102 102),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2689,(R (R Z7030 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3684,(R (R Z7802 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5292 u87 87),Z1023,Z1023⟩,⟨Z2034,Z5958,Z2034,Z2034⟩,⟨Z2895,(R (R Z7271 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1294,Z5417,Z1294,Z1294⟩,⟨(R u42 Z2243 42),(R Z6481 u47 47),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4509 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨(R Z2501 u128 128),Z6909,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3489,(R Z7670 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z778 32),Z4703,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1762 u106 106),(R Z5731 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2709 124),(R Z7079 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3724,(R (R Z7827 u46 46) u47 47),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4208 u87 87) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1114 86),Z5319,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6065 u31 31),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u57 Z2921 57),(R Z7298 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4362,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5456 u103 103),Z1328,Z1328⟩,⟨(R Z2320 u46 46),Z6622,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7471 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4546 u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1498,Z5579,Z1498,Z1498⟩,⟨Z2576,(R Z6937 u31 31),Z2576,Z2576⟩,⟨Z3575,(R (R Z7722 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z873,(R Z5194 u87 87),Z873,Z873⟩,⟨(R Z1817 u103 103),Z5792,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2738 117),(R Z7139 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4246 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1141,(R Z5356 u102 102),Z1141,Z1141⟩,⟨(R u42 Z2151 42),(R (R Z6230 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2946,(R (R Z7376 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z436,Z4396,Z436,Z436⟩,⟨(R Z1366 u31 31),Z5490,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2377,(R (R Z6710 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3339,(R Z7508 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z686 78),Z4632,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5675 u102 102),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2634,(R Z6989 u47 47),Z2634,Z2634⟩,⟨Z3615,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z935,(R Z5226 u87 87),Z935,Z935⟩,⟨(R u68 Z1857 68),Z5821,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z5231 u87 87),Z958,Z958⟩,⟨(R u68 Z1864 68),Z5827,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7194,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4257,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1155 u31 31),(R Z5362 u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u42 Z2160 42),(R (R Z6290 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2955 57),(R (R Z7392 u46 46) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4406,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨Z2428,(R (R Z6747 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3355,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z691 78),Z4645,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5681 u102 102),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2660 u123 123),(R (R Z7005 u31 31) u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3642,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R (R Z5266 u87 87) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),Z5852,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2834 117),(R Z7245 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4290,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u121 Z1268 121),Z5396,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R u124 Z3094 124),(R (R Z7422 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4488 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1405 32),(R Z5534 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6868 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3424,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z710 15),Z4676,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),(R Z5704 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),(R (R Z7036 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3692,(R (R Z7807 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3910,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5299 u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2042,Z6010,Z2042,Z2042⟩,⟨(R Z2906 u128 128),(R Z7280 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4336,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z5427,Z1305,Z1305⟩,⟨(R Z2267 u60 60),(R (R Z6530 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7454 u31 31),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4521 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1471 u31 31),Z5565,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2506 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3536,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1776,(R Z5737 u103 103),Z1776,Z1776⟩,⟨(R u53 Z2724 53),Z7107,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3738,(R (R Z7836 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4222 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1119 86),(R Z5328 u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2083,(R (R Z6098 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4376 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,Z5473,Z1336,Z1336⟩,⟨Z2326,(R Z6662 u47 47),Z2326,Z2326⟩,⟨Z3257,(R Z7479 u46 46),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z634 78),Z4600,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1507,(R (R Z5654 u102 102) u103 103),Z1507,Z1507⟩,⟨Z2585,(R (R Z6945 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3585,(R Z7735 u31 31),Z3585,Z3585⟩⟩,⟨⟨(R Z890 u22 22),(R Z5201 u87 87),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1828 4),Z5802,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7160 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u87 87),(R (R Z5249 u87 87) u102 102),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1879 53),Z5833,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R Z7199 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R Z4270 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),(R Z5369 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2193,Z6306,Z2193,Z2193⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7397 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z499 15),Z4416,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1379,Z5504,Z1379,Z1379⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6789 u46 46),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3373,(R Z7574 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z695 78),Z4652,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1618 32),(R Z5686 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2666,(R Z7012 u46 46),Z2666,Z2666⟩,⟨Z3672,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5283 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2001 u47 47),Z5859,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2865,(R (R Z7256 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4296,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1276 121),Z5404,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,(R (R Z6398 u64 64) u128 128),Z2233,Z2233⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z7431 u47 47),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4493 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1423,(R Z5540 u103 103),Z1423,Z1423⟩,⟨Z2485,(R (R Z6883 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3441,Z7641,Z3441,Z3441⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4690,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1706,(R Z5721 u103 103),Z1706,Z1706⟩,⟨(R u124 Z2700 124),(R (R Z7052 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3712,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3966,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1103 86),(R Z5305 u87 87),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2047,(R (R Z6028 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2910 u128 128),(R Z7288 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4350,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,(R Z5445 u102 102),Z1315,Z1315⟩,⟨(R u124 Z2285 124),(R (R Z6566 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z7460 u31 31) u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4530 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,Z5570,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6924,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3542,(R Z7693 u46 46),Z3542,Z3542⟩⟩,⟨⟨(R u65 Z840 65),Z4719,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,(R Z5743 u103 103),Z1793,Z1793⟩,⟨(R u53 Z2728 53),Z7123,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3758,(R (R Z7842 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4230 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1124 86),Z5334,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2102 57),Z6130,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2934 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4385,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,Z5481,Z1340,Z1340⟩,⟨Z2334,(R Z6674 u46 46),Z2334,Z2334⟩,⟨(R Z3263 u123 123),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z679 78),Z4616,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),(R (R Z5658 u102 102) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2607,(R Z6968 u47 47),Z2607,Z2607⟩,⟨Z3593,(R Z7745 u47 47),Z3593,Z3593⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z5210 u87 87) u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1836 4),Z5809,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R Z5254 u87 87) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5839,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2810 53),(R Z7223 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z4280,Z228,Z228⟩,⟨(R u86 Z1224 86),Z5386,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2210 u47 47),Z6326,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3010 57),Z7409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,Z4420,Z517,Z517⟩,⟨(R Z1390 u123 123),(R Z5523 u102 102),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6823,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z699 78),Z4660,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5692 u102 102),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2672,(R Z7023 u46 46),Z2672,Z2672⟩,⟨Z3680,(R Z7799 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5288 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2031,Z5868,Z2031,Z2031⟩,⟨(R Z2883 u64 64),(R (R (R Z7264 u31 31) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨Z1282,Z5410,Z1282,Z1282⟩,⟨(R Z2240 u123 123),Z6450,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7439,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4505 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),Z5555,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2493,Z6905,Z2493,Z2493⟩,⟨Z3465,(R Z7654 u31 31),Z3465,Z3465⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4695,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u42 Z1729 42),(R Z5727 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2705,Z7076,Z2705,Z2705⟩,⟨Z3719,(R (R Z7822 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4198 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1108 86),(R Z5315 u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2073,Z6046,Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4355,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,(R Z5450 u102 102),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z6600 u31 31) u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3208 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z599,(R Z4538 u103 103),Z599,Z599⟩,⟨Z1495,Z5575,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z4731,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u103 103),(R Z5752 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2735 53),(R Z7134 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3762,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4238 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1128 86),(R (R Z5352 u102 102) u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z7364 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4393,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u31 31),Z5486,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2345,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2345,Z2345⟩,⟨Z3331,Z7495,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z683 78),Z4626,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5672 u102 102),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2611,(R Z6979 u47 47),Z2611,Z2611⟩,⟨Z3601,(R Z7759 u46 46),Z3601,Z3601⟩⟩,⟨⟨Z917,(R Z5220 u87 87),Z917,Z917⟩,⟨(R u68 Z1851 68),Z5817,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z7180,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z5260 u87 87) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z5845,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),(R Z7234 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4284,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z6342,Z2217,Z2217⟩,⟨(R u57 Z3014 57),Z7416,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4480 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1394,(R Z5527 u102 102),Z1394,Z1394⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z6847 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3415,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z703 78),Z4671,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1663 1),(R Z5698 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R (R Z7031 u46 46) u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3686,Z7803,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u53 Z1036 53),(R Z5293 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨Z2897,(R Z7274 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z341 4),Z4311,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,(R Z5419 u102 102),Z1296,Z1296⟩,⟨(R u42 Z2246 42),(R (R Z6490 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7447,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z569,(R Z4511 u102 102),Z569,Z569⟩,⟨Z1455,Z5560,Z1455,Z1455⟩,⟨Z2502,Z6910,Z2502,Z2502⟩,⟨Z3493,(R (R Z7672 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z797 78),Z4704,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5732 u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u124 Z2710 124),(R (R Z7081 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3729,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4210 u87 87) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1115 86),Z5321,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6074,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2922 57),Z7299,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4363,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R Z5457 u103 103),Z1329,Z1329⟩,⟨(R Z2321 u47 47),(R (R Z6626 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4548 u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1499,Z5580,Z1499,Z1499⟩,⟨Z2581,Z6938,Z2581,Z2581⟩,⟨Z3577,(R Z7723 u46 46),Z3577,Z3577⟩⟩,⟨⟨Z879,(R (R Z5196 u87 87) u102 102),Z879,Z879⟩,⟨Z1818,Z5794,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R (R Z7142 u31 31) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4248 u87 87),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1150 u31 31),(R Z5357 u102 102),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u42 Z2152 42),Z6234,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u57 Z2951 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,Z4398,Z440,Z440⟩,⟨(R Z1367 u31 31),Z5492,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u78 Z2378 78),Z6716,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3341,(R (R Z7511 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z687 78),Z4636,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1592,(R Z5676 u102 102),Z1592,Z1592⟩,⟨Z2635,(R (R Z6991 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3617,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨Z938,(R Z5227 u87 87),Z938,Z938⟩,⟨(R u68 Z1859 68),Z5822,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z7190,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34169 ok34169)
