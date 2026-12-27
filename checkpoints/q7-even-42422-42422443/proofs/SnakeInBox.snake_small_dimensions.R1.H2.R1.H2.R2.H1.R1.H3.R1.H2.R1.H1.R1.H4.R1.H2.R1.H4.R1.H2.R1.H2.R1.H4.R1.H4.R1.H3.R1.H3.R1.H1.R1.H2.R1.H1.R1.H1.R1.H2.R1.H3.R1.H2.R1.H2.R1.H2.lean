import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s41237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 120956614328346) (lf 90117)) (node (lf 125905424130211) (lf 1144026463994478599) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 9372080995515052818484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 14898978878) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3539291) (lf 127554355527716) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 918833285130780700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 8412643151291691417676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 990879888347234316) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 8925839388) (lf 1044957171689521208) (lf 1204243)) (node (lf 103915996995733) (lf 1008905279020367916) (lf 103915996995733) (lf 103915996995733)) (node (lf 14161584277) (lf 1022435872064864268) (lf 14161584277) (lf 14161584277)) (node (lf 1024117) (lf 7674692289463813898254) (lf 1024117) (lf 1024117))) (node (node (lf 12550627467) (lf 963865983540641799) (lf 127557845188696) (lf 12550627467)) (node (lf 68723570745373) (lf 8486340039101441851438) (lf 68723570745373) (lf 68723570745373)) (node (lf 190221015138330) (lf 1022413883174158368) (lf 190221015138330) (lf 190221015138330)) (node (lf 3195139) (lf 990906277163565076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3506491) (lf 96767761055776) (lf 1138823)) (node (lf 127005338427555) (lf 1026938371845161046) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1008919572671742006) (lf 14027399367) (lf 14027399367)) (node (lf 860263) (lf 1044959922079203408) (lf 860263) (lf 860263))) (node (node (lf 24740957921293) (lf 3408231) (lf 11140579366) (lf 24740957921293)) (node (lf 97318524477583) (lf 139646432886812) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 9372081008709192351820) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 990893082486964236) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465171) (lf 113258757996572) (lf 122060556173372) (lf 29139004465171)) (node (lf 34638441930775) (lf 1008908577555300396) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1022425976594284558) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 6789077440436839301140) (lf 974903) (lf 974903))) (node (node (lf 10805797015) (lf 1026919677798285319) (lf 10805797015) (lf 10805797015)) (node (lf 12685025441) (lf 9298122879135705120814) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621446862) (lf 1022418281489170468) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293453) (lf 87970996813846) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3211591) (lf 7969930276531855818784) (lf 1220741)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1135033558256894006) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 2056414) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 999902483180912688) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 963883575726948380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465169) (lf 8412724221582542372950) (lf 5436465169) (lf 5436465169)) (node (lf 13577299093589848621104) (lf 114358605185036) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14429642899) (lf 139646432673799) (lf 1818686) (lf 14429642899)) (node (lf 11511025036863824265240) (lf 1008923970718318636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415255) (lf 124809469132820) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862825528) (lf 990879888884105236) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1318945) (lf 125353251864630) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1008905279020384308) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 936839988602601510) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 103364159832086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3342673) (lf 7674674287159932289060) (lf 1187975)) (node (lf 3959808043) (lf 125351036813340) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 8412679170193105797178) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056431) (lf 81373255860236) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3219847) (lf 990895284463042616) (lf 2214731789)) (node (lf 1482805) (lf 1135032458745249820) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 9298194966416557129828) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056437) (lf 87970459942926) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 125353251864620) (lf 999917877820325958) (lf 14563877015)) (node (lf 103916399583387) (lf 8264952088618760306734) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348761) (lf 1044959918186889238) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054703804) (lf 7969822183543728963604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2886000675) (lf 1035930177937129530) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 8265069185507607035956) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 936849884207251512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 14899396630) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 999913476820959258) (lf 155655)) (node (lf 1026913085091496068) (lf 1008919575289135182) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 1008908577555300406) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 124809335308356) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2885902347) (lf 3440993) (lf 8560081975002093977638) (lf 2885902347)) (node (lf 26941189349415) (lf 1026919677798285340) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364581849158054887438) (lf 8265105227498765598796) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 6936714439023520940044) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 95666571690012) (lf 120958896029756) (lf 3422740499)) (node (lf 101716973625493) (lf 102258474139692) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449541) (lf 9396051980) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 1044913185855356942) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 1135002771930857477) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021045) (lf 7896125293534955274286) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 124805307678752) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 118757188632596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3244351) (lf 101165807632416) (lf 1335435)) (node (lf 1035923583082487942) (lf 1135024762163740679) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 1008923970718318646) (lf 14564270277) (lf 14564270277)) (node (lf 7047258185) (lf 124809335472216) (lf 7047258185) (lf 7047258185))) (node (node (lf 80999653353768227677749252) (lf 3539303) (lf 8560226090190170095654) (lf 80999653353768227677749252)) (node (lf 792729753094504590) (lf 1008908577555300380) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125297862) (lf 9298122896727891165262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 999902480764993548) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 123151744991239) (lf 14899707964) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 1144016568389681196) (lf 34638307680279) (lf 34638307680279)) (node (lf 47834326425623) (lf 15234875406) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 82473304375316) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966595735) (lf 1144013270325116980) (lf 14966595735) (lf 14966595735)) (node (lf 12617973920) (lf 9298167915131978907694) (lf 12617973920) (lf 12617973920)) (node (lf 193520556769312) (lf 1022431475628900388) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260687) (lf 7674593214670058078230) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3342663) (lf 118757993938976) (lf 188423)) (node (lf 15637749927) (lf 1144039658738401380) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 7896125300132025040954) (lf 13893197963) (lf 13893197963)) (node (lf 909387) (lf 6493893502061884063756) (lf 909387) (lf 909387))) (node (node (lf 11745239183) (lf 3391859) (lf 7969876242132420296752) (lf 11745239183)) (node (lf 1466419) (lf 1135020364117164060) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 8486529212276024311894) (lf 6510223433) (lf 6510223433)) (node (lf 974965) (lf 14899314700) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 98964972404780) (lf 7969930296323065118788) (lf 2214797335)) (node (lf 1531963) (lf 1144031961552699436) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1022401787874983958) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 7231862348601457147924) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164750401552) (lf 138547525812278) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953832472922519257092) (lf 7600896326860307644468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714698912) (lf 124806381420592) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244315) (lf 10066837526) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187973) (lf 3490135) (lf 7674692301558441803812) (lf 1187973)) (node (lf 11745452195) (lf 95661135872028) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 8412724206189379584058) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 8559964867118130970636) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3441021) (lf 122058139222072) (lf 5436088337)) (node (lf 29140480991253) (lf 1144052852273938460) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151171) (lf 1022395190134030348) (lf 5839151171) (lf 5839151171)) (node (lf 2056439) (lf 7305658328797149446158) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 139646432804871) (lf 14899789894) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 918829986595913774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288921) (lf 1022418280818081818) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 990895282047123476) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1144016568860000314) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9371873829932193398836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 12348842040) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309863) (lf 990879889286758426) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 14765211674) (lf 548875)) (node (lf 1368103) (lf 1035941173053407310) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1144016568389681206) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 1022435875957178438) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624254603) (lf 3539297) (lf 990893084231794726) (lf 13624254603)) (node (lf 34637904994319) (lf 102258474139676) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 9371909871923351961676) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 7674593209172499939340) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 9060139036) (lf 107764756545596) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 123151745204268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482261) (lf 1022399588314824718) (lf 16443482261) (lf 16443482261)) (node (lf 16980549813) (lf 990906276760911886) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 1144009971924451374) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 7896134300734210031662) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321431) (lf 124809335013408) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 127553281785876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3547567) (lf 103364830920736) (lf 1597603)) (node (lf 3288670247) (lf 1026943869269082208) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1144031961552699446) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659657) (lf 15235481688) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017453136398098436) (lf 3457387) (lf 14765309990) (lf 81000834017453136398098436)) (node (lf 1071953480082833550) (lf 1144016568389681180) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 9298167932724164952142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 122055186432012) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 125353386082332) (lf 13288128574) (lf 12147957909)) (node (lf 93696104703966975552176150) (lf 1026932871938015276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713690646) (lf 1022405086275698708) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783959) (lf 7674539170375017906196) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966546575) (lf 102263641554998) (lf 14966546575) (lf 14966546575)) (node (lf 1597507) (lf 9371972905825460846638) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 1044959919126413348) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 7674638250666331865110) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3490125) (lf 127554087092256) (lf 1237127)) (node (lf 12416589993) (lf 95660598984732) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 3539315) (lf 8560226095687728234544) (lf 113811198697611)) (node (lf 3959873587) (lf 1035945568885194780) (lf 3959873587) (lf 3959873587)) (node (lf 114912858316945) (lf 9371981935014948159574) (lf 114912858316945) (lf 114912858316945)) (node (lf 974947) (lf 81373390077966) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 9060139052) (lf 118760409858116) (lf 3825410069)) (node (lf 34638576050203) (lf 1144037459110920236) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208915598835820) (lf 90169885884436) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10625756950164750401552) (lf 918836587625283642) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758931139) (lf 9297996781644673400884) (lf 13758931139) (lf 13758931139)) (node (lf 843875) (lf 1044959919931719728) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 108861718052886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253521) (lf 3277145) (lf 11006361636) (lf 1253521)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 8486529196882861523002) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023323630321834) (lf 6936669403027247153164) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3359103) (lf 107764488110136) (lf 11879456911)) (node (lf 33538661720085) (lf 1008901980485435436) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 1022405085738827788) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 7674638246268285353998) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 95666571755566) (lf 118761215164496) (lf 1269787)) (node (lf 33539064504349) (lf 1026916379263418414) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564384921) (lf 1022431474957811738) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884563640382) (lf 936830091722735636) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1351717) (lf 963882479369502796) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 9371909858729212428340) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041039229092) (lf 1130511271226540092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 91269800181786) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 90170691190816) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1144027564110495822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 1035940071326974006) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 1022435876628267088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 3457381) (lf 990895283255083046) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 123151745204252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606508239) (lf 9371954907919625748556) (lf 131406606508239) (lf 131406606508239)) (node (lf 909359) (lf 8560081960708442816524) (lf 909359) (lf 909359))) (node (node (lf 12013756563) (lf 112159112134684) (lf 8560226102284798001212) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 139646432886828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854691476) (lf 1022408384407977998) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023543) (lf 14765113358) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799962132) (lf 927840488210939956) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1432213954964701238) (lf 9371873826633658515502) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 140202699579599) (lf 15235022880) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 6125039690877872898070) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3260741) (lf 7674728328156437577760) (lf 172037)) (node (lf 3825541157) (lf 1135030260326170720) (lf 3825541157) (lf 3825541157)) (node (lf 630859) (lf 1144037459110920246) (lf 630859) (lf 630859)) (node (lf 1049465172316979368) (lf 2056412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112159850864772) (lf 3375473) (lf 7674674293757002055728) (lf 112159850864772)) (node (lf 3288719401) (lf 1026932871938015260) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 9371972923417646891086) (lf 5436465229) (lf 5436465229)) (node (lf 7315529777) (lf 108861046964236) (lf 7315529777) (lf 7315529777))) (node (node (lf 10256777027746147745798) (lf 138546786828295) (lf 120960775290942) (lf 10256777027746147745798)) (node (lf 3825655849) (lf 1008919572671741996) (lf 3825655849) (lf 3825655849)) (node (lf 135804653084887) (lf 1022425976996937748) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 6789122476433113088020) (lf 7852597337) (lf 7852597337))) (node (node (lf 122056529363094) (lf 117656804573238) (lf 122056529363094) (lf 122056529363094)) (node (lf 13356277955) (lf 837768490630168628) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1022418281623388198) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 990893083158052886) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3457359) (lf 7674638258362913259556) (lf 204817)) (node (lf 1400875) (lf 112155286667292) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 8486430117691059191866) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3424633) (lf 14899609648) (lf 1140973581)) (node (lf 12148170899) (lf 1035951066443415580) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322191048) (lf 9371972933313251541088) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811059) (lf 82472901722126) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 113258623778860) (lf 999913479773749318) (lf 5973155865)) (node (lf 11584825526706189451290) (lf 1144040757645852716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798002144061472918) (lf 1022431474689376278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585663037500) (lf 999895884231999508) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1843361) (lf 1008908580172857402) (lf 1843361) (lf 1843361)) (node (lf 125907840344261) (lf 8265060178308352278580) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1022420481854636088) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 114359276273686) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3391835) (lf 114360215797796) (lf 1646745)) (node (lf 33538393350181) (lf 1135002771930857500) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 9371981919621785370682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893005) (lf 84671790792716) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 3473791) (lf 114361557975096) (lf 14026940557)) (node (lf 103916265447603) (lf 98959670804524) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836819) (lf 1022420478901846028) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 7674674275065304383502) (lf 1859763) (lf 1859763))) (node (node (lf 3959644179) (lf 918829990421299246) (lf 14899871824) (lf 3959644179)) (node (lf 68723570860061) (lf 7600896323561772761134) (lf 68723570860061) (lf 68723570860061)) (node (lf 5570650139) (lf 1044959918455324698) (lf 5570650139) (lf 5570650139)) (node (lf 140204511772894) (lf 8560172037099036901396) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 88253503491431971867082756) (lf 1035940073407561804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 8486529193584326639668) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 1044959920737026108) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 990895282449776666) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 1044919782925123610) (lf 155653)) (node (lf 125906229436579) (lf 963883578881130574) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 918836583665713206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1859646) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812045835) (lf 3318163) (lf 6789194543922755797030) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 927840484519739420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 8486430127586663841868) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 8560009903114404757516) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 2953019399) (lf 14899675192) (lf 1543675923)) (node (lf 99517816152213) (lf 1026919677798285356) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832836805) (lf 124809334849548) (lf 14832836805) (lf 14832836805)) (node (lf 958565) (lf 990895281644470286) (lf 958565) (lf 958565))) (node (node (lf 102264984453258) (lf 1008901982968873006) (lf 1818844) (lf 102264984453258)) (node (lf 11658617006051033448476) (lf 9297996778346138517550) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101305037) (lf 1022418281220735008) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 999913476418306068) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3522875) (lf 7674674284960909033504) (lf 1204359)) (node (lf 783718705347707014) (lf 1035945571099918422) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 1035941170838618166) (lf 14564270279) (lf 14564270279)) (node (lf 7047274537) (lf 13959454800) (lf 7047274537) (lf 7047274537))) (node (node (lf 42333143965709) (lf 3424615) (lf 990899681301659686) (lf 42333143965709)) (node (lf 131403519221927) (lf 918836583665713180) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 8265105228598277226574) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735087) (lf 8560117989505461846028) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004497941) (lf 117656670355484) (lf 1044956072446328892) (lf 29139004497941)) (node (lf 31339772698647) (lf 1026922976333217836) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1022431474152505358) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 6936651393026784149524) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797007) (lf 1035926879268028468) (lf 10805797007) (lf 10805797007)) (node (lf 12416589985) (lf 9371909855430677545006) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1022420480512458788) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 90170020102166) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3227975) (lf 990906277968871456) (lf 1351813)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1144040757645852726) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 15571116136) (lf 893003) (lf 893003))) (node (node (lf 9961593105863934074886) (lf 3506545) (lf 8560136023695180660784) (lf 9961593105863934074886)) (node (lf 11879702697) (lf 1008919572671741980) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 8486511197877514797142) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 118756651761676) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 963853893275631750) (lf 139647037456412) (lf 15570108478) (lf 963853893275631750)) (node (lf 12416622761) (lf 1026938369496236076) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1044959918052671508) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693418338862694456) (lf 8560009907512451268628) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 53328528777241) (lf 126452763508790) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 1135006070465806388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 1022431475763118118) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326231) (lf 936831191234363414) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3359063) (lf 990893084097576996) (lf 1253511)) (node (lf 3959775267) (lf 138546786959388) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849485) (lf 8486466146488078221370) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 6124994649384040972300) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3375485) (lf 8560136028093227171896) (lf 3288473613)) (node (lf 33538930286643) (lf 1144039658134208540) (lf 33538930286643) (lf 33538930286643)) (node (lf 1008921229187940496) (lf 9371981942711529554020) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007267) (lf 999889286759481358) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 138547391594540) (lf 8560262136579375169606) (lf 10805780629)) (node (lf 1126003273486450858) (lf 9297969756748374245422) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 5973401673) (lf 15234940950) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054572732) (lf 8560117993903508357140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11208532131) (lf 1135009369605242938) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 8412643138097551884340) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 1022431476971077688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 127553416003606) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 8560226083593100328986) (lf 548871)) (node (lf 8412526037914533249156) (lf 1026933971449659397) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1026922976333217846) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 15235317828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722763) (lf 3473761) (lf 96768163708966) (lf 9597722763)) (node (lf 26941189349391) (lf 1035926877187244060) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551566) (lf 8412679180088710447180) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 98964972404764) (lf 122058407657532) (lf 10134659219)) (node (lf 134702591025317) (lf 112155286749228) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564237461) (lf 15234859020) (lf 14564237461) (lf 14564237461)) (node (lf 7852564533) (lf 9529966606) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 1135002772535476270) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091061) (lf 8265060175009817395246) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295948) (lf 1022425977802244128) (lf 138553499295948) (lf 138553499295948)) (node (lf 3547567) (lf 14765162516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3277119) (lf 7674692299359418548256) (lf 1597579)) (node (lf 1035923583015338118) (lf 1135024762902249558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 1026938369496236086) (lf 15638012101) (lf 15638012101)) (node (lf 7047258153) (lf 124809469689944) (lf 7047258153) (lf 7047258153))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 114360350015526) (lf 81000833945388945089052676)) (node (lf 1071953480082866342) (lf 1026922976333217820) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191291231262545068174) (lf 9371909873022863589454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 8560136003903971360780) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 125351036682245) (lf 127555966140476) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 927853678659469356) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 16845488142) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798647) (lf 5903651739295679725588) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595727) (lf 1144013269854748679) (lf 14966595727) (lf 14966595727)) (node (lf 12617908384) (lf 9371954891426951331886) (lf 12617908384) (lf 12617908384)) (node (lf 193520556703776) (lf 1022435873675477028) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326223) (lf 990883187553255446) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3375437) (lf 1044956070567280672) (lf 319495)) (node (lf 11879653541) (lf 1135033558861054054) (lf 11879653541) (lf 11879653541)) (node (lf 927853687049044106) (lf 8265060181606887161914) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909355) (lf 7674485122781442850828) (lf 909355) (lf 909355))) (node (node (lf 13892722831) (lf 3424627) (lf 107763951239216) (lf 13892722831)) (node (lf 3691421747) (lf 1144027563506122780) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 9298185951520720978006) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 127552744914956) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 3624239109) (lf 8560226106682844512324) (lf 3825410071)) (node (lf 34638710399019) (lf 1026943867054456876) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609976533143) (lf 1022405086409916438) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 7674584206371291693076) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455658008) (lf 139646903238710) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926681079912863791333380) (lf 7896044232040197341236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 1022425978875985968) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277083) (lf 990899680227917846) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3178841) (lf 999902482375606308) (lf 1253509)) (node (lf 12550791339) (lf 837765192095219740) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 8486511182484352008250) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056395) (lf 82472767504396) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3473789) (lf 1044936275599540280) (lf 5436219409)) (node (lf 33538930286629) (lf 95661135872044) (lf 33538930286629) (lf 33538930286629)) (node (lf 680003) (lf 1022398488668962828) (lf 680003) (lf 680003)) (node (lf 2023651) (lf 999890386271125518) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 139647037456428) (lf 127556637229126) (lf 14563942553)) (node (lf 1126002723126591642) (lf 927837185984872494) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12691792317210438467608) (lf 1022420479841370138) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244697710) (lf 999902481301864468) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013854883) (lf 1144016568994218042) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 15235219512) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309867) (lf 87971265249306) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 14899429402) (lf 286739)) (node (lf 56628540153895) (lf 1135020364721520718) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416069) (lf 963882476215304246) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 124809469542470) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403045515) (lf 3375461) (lf 8560118003799113007142) (lf 10403045515)) (node (lf 34637770711055) (lf 112155286749212) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 8412724216084984234060) (lf 122609573945543) (lf 122609573945543)) (node (lf 909415) (lf 8560036924712169029644) (lf 909415) (lf 909415))) (node (node (lf 10403111059) (lf 102258473926661) (lf 990900782289698876) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 125351036895276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 1022401787338113038) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 114358739402766) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477269) (lf 98964972421172) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705583) (lf 8265069182209072152622) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 124809469231136) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 6125012669280108625942) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 936836688792502304) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1026943869403299936) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1026943867054456886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 16846094424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79174300680324) (lf 3506539) (lf 14899527718) (lf 79174300680324)) (node (lf 1071952929991475342) (lf 927853678659469340) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 9371954909019137376334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712428351662) (lf 1044912086343729164) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 810731505810817156) (lf 126452897726492) (lf 120960238354494) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 1135019264605519916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 1022407285298987028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 990876590349172756) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966513807) (lf 112159112134710) (lf 14966513807) (lf 14966513807)) (node (lf 4765294659) (lf 9298194936729743179822) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 15235055652) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277077) (lf 96767089967126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3359055) (lf 8560036937906308562980) (lf 1368199)) (node (lf 15637815465) (lf 98959536521244) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164704931299370) (lf 6051198665889813790732) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13892968591) (lf 3252619) (lf 114361021104176) (lf 13892968591)) (node (lf 3691405347) (lf 1135024762163740700) (lf 3691405347) (lf 3691405347)) (node (lf 123709085573321) (lf 9372081014206750490710) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 6124994650483552600078) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 102263507337260) (lf 14765555780) (lf 5972893717)) (node (lf 11584834534455804051498) (lf 1035953265466703916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8191327264458147414166) (lf 1022413882503069718) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037500) (lf 8560036929110215540756) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1319065) (lf 927843786745823290) (lf 1319065) (lf 1319065)) (node (lf 125907840311491) (lf 9371783757939645825076) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 11811971120) (lf 811075) (lf 811075)) (node (lf 3522845) (lf 7969930271034297679894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384593) (lf 3293529) (lf 990899681167441956) (lf 1384593)) (node (lf 837765199679471754) (lf 1008901980485435420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 9298185936127558189114) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 7674539165976971395084) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3383707) (lf 108863999754296) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 1026916379263352876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 1022407284762116108) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 999895883829346318) (lf 2056403) (lf 2056403))) (node (node (lf 1946378259) (lf 837765192095219717) (lf 122060556337232) (lf 1946378259)) (node (lf 68723570860085) (lf 1135002771930923054) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272265) (lf 1022435873004388378) (lf 15101272265) (lf 15101272265)) (node (lf 140204310388959) (lf 122055723302932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29140078370853) (lf 1008918475643289676) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 8486511179185817124916) (lf 118211393167559) (lf 118211393167559)) (node (lf 8707908163813707907236) (lf 1022425979681292348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 96767358402586) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 747685503234785312) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1008923973201428566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 1135019264605519926) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 120960238510160) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3506533) (lf 8560136018197622521894) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 125351036895260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 8486529206778466173004) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 96766418878476) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 112155286536199) (lf 114361826410556) (lf 14161240211)) (node (lf 31339772796967) (lf 918836583665713196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070428668052) (lf 1022413881966198798) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1040503) (lf 14899331086) (lf 1040503) (lf 1040503))) (node (node (lf 10478020867438799962124) (lf 963869285229969460) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1432213954964701230) (lf 8265105211006091182126) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14967038159) (lf 16845635616) (lf 14967038159) (lf 14967038159)) (node (lf 3195149) (lf 6789122477532624715798) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3293509) (lf 7969876233336327274528) (lf 303109)) (node (lf 7046766629) (lf 1135030260460388448) (lf 7046766629) (lf 7046766629)) (node (lf 647243) (lf 1035953265466703926) (lf 647243) (lf 647243)) (node (lf 128108541313192) (lf 127558584352872) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1171471) (lf 3408241) (lf 999900284157624368) (lf 1171471)) (node (lf 3288719377) (lf 1035940071326973980) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412361) (lf 9298194954321929224270) (lf 53331750412361) (lf 53331750412361)) (node (lf 7047094321) (lf 990906276626694156) (lf 7047094321) (lf 7047094321))) (node (node (lf 84023517546404981246148614) (lf 138547525812252) (lf 14496235582) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 1026933971449659436) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 1022431474555158548) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852466233) (lf 6936696429023057936404) (lf 7852466233) (lf 7852466233))) (node (node (lf 122056529363086) (lf 123154228576310) (lf 122056529363086) (lf 122056529363086)) (node (lf 13624713411) (lf 918833285130797108) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1130506871703568422) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 101165136543766) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335889) (lf 3490127) (lf 999895885305741348) (lf 335889)) (node (lf 3154485291) (lf 113254932512796) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531337228) (lf 9298086856935755857978) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 7674512144379207122956) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3449251) (lf 127555160834096) (lf 2214731791)) (node (lf 12550824099) (lf 1135030259721961500) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 9298194964217533874272) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 679987) (lf 84671925010446) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 113258757996588) (lf 8560226107782356140102) (lf 10268893333)) (node (lf 11584834533905444192282) (lf 1144052852273938476) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798001593970114710) (lf 1022435872735952918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 8560081965106489327636) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813457) (lf 1026922978548154426) (lf 15100813457) (lf 15100813457)) (node (lf 15369576645) (lf 8412634130898297126964) (lf 15369576645) (lf 15369576645)) (node (lf 1859779) (lf 1130506872911527992) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 118757322850326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646761) (lf 3440987) (lf 1044956070835716132) (lf 1646761)) (node (lf 26941055082509) (lf 1144009971319816220) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 9372080998813587701818) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892973) (lf 6493974566855176880140) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 3506559) (lf 118759604551736) (lf 11879587985)) (node (lf 101716973740197) (lf 837768490630152236) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352197) (lf 1130506869958737932) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 999900281875922958) (lf 1728691) (lf 1728691))) (node (node (lf 3959644171) (lf 927837189676056622) (lf 127557308317776) (lf 3959644171)) (node (lf 33538661785629) (lf 7896044228741662457902) (lf 33538661785629) (lf 33538661785629)) (node (lf 23220338762) (lf 15234973722) (lf 23220338762) (lf 23220338762)) (node (lf 140204511707358) (lf 107762072190996) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88255274378863047984037892) (lf 1135019265209892940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 9298185932829023305780) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 12617277500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 999902481704517658) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 10335272986) (lf 548869)) (node (lf 125906229469349) (lf 963883579015348302) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093574) (lf 927843783054671926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 2056254) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2885787659) (lf 3375457) (lf 7674638259462424887334) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 963869282075574300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 9298086866831360507980) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 87970325725196) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 9060057116) (lf 127555697705016) (lf 1812111379)) (node (lf 103916265447589) (lf 1135006070465789996) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482329) (lf 124809469067276) (lf 16443482329) (lf 16443482329)) (node (lf 958517) (lf 8560136005003482988558) (lf 958517) (lf 958517))) (node (node (lf 18143888236565) (lf 1026916381478387758) (lf 15571058792) (lf 18143888236565)) (node (lf 12685107381) (lf 9371783754641110941742) (lf 12685107381) (lf 12685107381)) (node (lf 16980386013) (lf 1022420480244023328) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3195197) (lf 7969822190140798730272) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1135024762163740677) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 1135020364117164086) (lf 15638012103) (lf 15638012103)) (node (lf 7047274537) (lf 15235416144) (lf 7047274537) (lf 7047274537))) (node (node (lf 42334217707533) (lf 3457383) (lf 108862791794726) (lf 42334217707533)) (node (lf 131403519221903) (lf 927843783054671900) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 8412679181188222074958) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 117656804573212) (lf 14765490236) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 1035930175722176556) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1022435872199081998) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800663) (lf 7969669061156398088212) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966595739) (lf 1135006071070359604) (lf 14966595739) (lf 14966595739)) (node (lf 103366442483872) (lf 8412724199592309817390) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 1022424878559035428) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 6936723451720333836310) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3260743) (lf 8560226086891635212320) (lf 1613957)) (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1144052852273938486) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 16846225512) (lf 892971) (lf 892971))) (node (node (lf 9961593105863866925062) (lf 3539313) (lf 103365904662576) (lf 9961593105863866925062)) (node (lf 11879702673) (lf 1026933971449659420) (lf 11879702673) (lf 11879702673)) (node (lf 6510223437) (lf 9298167937122211463254) (lf 6510223437) (lf 6510223437)) (node (lf 1657385142991847472) (lf 1044956069225103372) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1253401) (lf 95666437472300) (lf 7969885260326791331908) (lf 1253401)) (node (lf 12416622745) (lf 1035945568885194796) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 15234924564) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872483031964266987576) (lf 87970862596116) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 53328528777233) (lf 126452897726518) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 1144013269854765108) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 1044959919260631078) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162395) (lf 972859988790198294) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3408215) (lf 8560118002699601379364) (lf 1384583)) (node (lf 3959775243) (lf 139646432804892) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 9298122885732774887482) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 675616914080448524) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3391869) (lf 103366441533496) (lf 5435957261)) (node (lf 31339638579237) (lf 1135033558256893980) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 9372081021903331885156) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 8560027918612425900046) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 139646432804869) (lf 122060556255302) (lf 12416393365)) (node (lf 1126003273486450842) (lf 9371756733043346669614) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401625) (lf 16845553686) (lf 5973401625) (lf 5973401625)) (node (lf 1139548160517701820) (lf 101165002326036) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 8486430114392524308532) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 1022435875017654328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 6936696432321592819738) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 114359544709146) (lf 155659)) (node (lf 1026919682161262724) (lf 1026933973664432206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416071) (lf 1035930175722176566) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941351) (lf 16845930564) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403029131) (lf 3490145) (lf 6936804525309719674918) (lf 10403029131)) (node (lf 34637904994343) (lf 1135006070465789980) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 8486466156383682871372) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484301) (lf 90169349013516) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 98965106622492) (lf 12616974396) (lf 10403094675)) (node (lf 103915996881045) (lf 113254932594732) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449493) (lf 16845471756) (lf 16443449493) (lf 16443449493)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 1135002772669693998) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198964) (lf 8412634127599762243630) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025162959) (lf 1022431475360464928) (lf 123710025162959) (lf 123710025162959)) (node (lf 3383707) (lf 1044957169273602068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3309887) (lf 990895282852429856) (lf 1335443)) (node (lf 1384489) (lf 1144031962157006934) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1035945568885194806) (lf 14564335817) (lf 14564335817)) (node (lf 860233) (lf 1044959922616074328) (lf 860233) (lf 860233))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 118758396592166) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1035930175722176540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 8412724217184495861838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 103363488743436) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182836931263069331460) (lf 125353251864604) (lf 13153894462) (lf 10182836931263069331460)) (node (lf 93696104730989123407855654) (lf 963882476215304236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 1022399588717477908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986667575) (lf 6493947549655459119124) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111055) (lf 1144013270459334708) (lf 10403111055) (lf 10403111055)) (node (lf 12349472928) (lf 8486529190285791756334) (lf 12349472928) (lf 12349472928)) (node (lf 1585320401054597152) (lf 124809335046180) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 91269531746326) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3391821) (lf 14765260832) (lf 581639)) (node (lf 12416524453) (lf 1144052852743716988) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 8412634134196832010298) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 78074720927756) (lf 811083) (lf 811083))) (node (node (lf 11745222795) (lf 3473779) (lf 108863462883376) (lf 11745222795)) (node (lf 3959857203) (lf 1008923970718318620) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 9371972927815693402198) (lf 114912858317001) (lf 114912858317001)) (node (lf 958547) (lf 999880490666328078) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 8925921324) (lf 114362363281476) (lf 5972893719)) (node (lf 34638710399003) (lf 1035951066443415596) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068439) (lf 1022407285433204758) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 990882087907393556) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455658000) (lf 139647037456438) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 11953940559313576148996) (lf 8264979113515059462196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013430876934635680) (lf 1022431476434206768) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375389) (lf 107762206408726) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384581) (lf 3211609) (lf 103365099356196) (lf 1384581)) (node (lf 11745452171) (lf 918829986595848220) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 9298167921729048674362) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 5903651734897633214476) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3506557) (lf 12348538936) (lf 9731956877)) (node (lf 33538930286613) (lf 837765192095219756) (lf 33538930286613) (lf 33538930286613)) (node (lf 679955) (lf 1022399588180606988) (lf 679955) (lf 679955)) (node (lf 2023635) (lf 8560036925811680657422) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 999917878491414608) (lf 14564139161)) (node (lf 1548349) (lf 963865983540707374) (lf 1548349) (lf 1548349)) (node (lf 15101272279) (lf 1130506870898262042) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563640382) (lf 8560136008302017871892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013887651) (lf 927853682350473292) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 8486466143189543338036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 16845832248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 90170288537626) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 127553684439066) (lf 548883)) (node (lf 56628540203047) (lf 1135020364855738446) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 1008918473160097846) (lf 5973286981) (lf 5973286981)) (node (lf 8781695141208057757862) (lf 1044959921408114758) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476787339) (lf 3391845) (lf 101166210285606) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 113254932594716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 8486511192379956658252) (lf 131405666967751) (lf 131405666967751)) (node (lf 1040495) (lf 6789194529629104635916) (lf 1040495) (lf 1040495))) (node (node (lf 12013723795) (lf 102263507337244) (lf 108864268189756) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 126450682740780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691524) (lf 1022405085873045518) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443547829) (lf 999917874062229518) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477261) (lf 837768495663366196) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216672815) (lf 8486430111093989425198) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 1044959918857977888) (lf 15101321423) (lf 15101321423)) (node (lf 3260681) (lf 693636810148102166) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1044923081460006944) (lf 1089541)) (node (lf 7046766631) (lf 1035951068523839584) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1035951066443415606) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 127558584336488) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918813498284261508) (lf 3539307) (lf 127554489745446) (lf 918813498284261508)) (node (lf 1450033) (lf 963882476215304220) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8486529207877977800782) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 9395748876) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 138546786828293) (lf 1044949469739221054) (lf 1237015)) (node (lf 1515577) (lf 1144026463994478636) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 1022418280415428628) (lf 122610110882003) (lf 122610110882003)) (node (lf 139654554501334) (lf 8559982885914686996500) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 87971266216078) (lf 113254932594695) (lf 87971266216078) (lf 87971266216078)) (node (lf 5570601027) (lf 9371981913024715604014) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179345) (lf 16845668388) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293461) (lf 6936804516513626652694) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3408207) (lf 91270471270436) (lf 1630343)) (node (lf 15637881001) (lf 3624239132) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 7896134307331279798330) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 6493920523659648335884) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 118759067680816) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 1144031961552699420) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573265) (lf 8486529217773582450784) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 7305586271203111387150) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 102263641554988) (lf 14899773508) (lf 3825475609)) (node (lf 11584834534455804051482) (lf 1135032458745249836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571222) (lf 1022418280549646358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208915598835772) (lf 91269397528596) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1319057) (lf 927843786880041018) (lf 1319057) (lf 1319057)) (node (lf 15369543875) (lf 7600977391653600460852) (lf 15369543875) (lf 15369543875)) (node (lf 811043) (lf 15235153968) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 999913476552523798) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3342681) (lf 107763145932836) (lf 1646737)) (node (lf 26941055131661) (lf 1026916379263352860) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 9371972912422530613306) (lf 130306960629901) (lf 130306960629901)) (node (lf 893029) (lf 990876589812301836) (lf 893029) (lf 893029))) (node (node (lf 10805715085) (lf 3408255) (lf 990906279579484216) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 1135002771930857516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 1022408384273760268) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 8560081961807954444302) (lf 2056371) (lf 2056371))) (node (node (lf 1946378251) (lf 837765197128482862) (lf 14765654096) (lf 1946378251)) (node (lf 33539064438813) (lf 1144009971319881774) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272217) (lf 124809334964250) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678942) (lf 1044916484390240276) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528357437477) (lf 1026932871938015237) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 1022431477239513148) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506477) (lf 990893083426488346) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 91270202834976) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1008923973335646294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 1144026463994478646) (lf 7047159881) (lf 7047159881)) (node (lf 7047274597) (lf 124809335406672) (lf 7047274597) (lf 7047274597))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 103365233573926) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 126450682740764) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 9371972922318135263308) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 7674674273965792755724) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 112159246352412) (lf 990910677894496316) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 927843783054671916) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269451923604) (lf 1022418280012775438) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974951) (lf 127552879132686) (lf 974951) (lf 974951))) (node (node (lf 10478020865789331144716) (lf 1008905281503756340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685090993) (lf 8412679163596036030510) (lf 12685090993) (lf 12685090993)) (node (lf 17114587351) (lf 1022408385884373028) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 720658407912374294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3342661) (lf 107762877497376) (lf 565253)) (node (lf 3825606697) (lf 1144037459580928096) (lf 3825606697) (lf 3825606697)) (node (lf 614467) (lf 1135032458745249846) (lf 614467) (lf 614467)) (node (lf 128108407095464) (lf 1818723) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9961448974183116652550) (lf 3441009) (lf 8560118009296671146032) (lf 9961448974183116652550)) (node (lf 3288703017) (lf 1135019264605519900) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 9371981930616901648462) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479568) (lf 999913475881435148) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10256777044238889312262) (lf 139646432673797) (lf 14899970110) (lf 10256777044238889312262)) (node (lf 3825639465) (lf 1135020364117164076) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1022435872601735188) (lf 135804250415303) (lf 135804250415303)) (node (lf 7047159865) (lf 7674566191972782178324) (lf 7047159865) (lf 7047159865))) (node (node (lf 122056529330318) (lf 123151745204231) (lf 122056529330318) (lf 122056529330318)) (node (lf 14161584323) (lf 927840484519755828) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 1022424878693253158) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 846759197478977558) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598033) (lf 3178833) (lf 8560081973902582349860) (lf 598033)) (node (lf 3959791659) (lf 117653515894812) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 9371873833230728282170) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 990873291277369356) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3473785) (lf 846777889176649784) (lf 3288473615)) (node (lf 12550824083) (lf 1144037459110920220) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 9371981940512506298464) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13651122103079349665842) (lf 6493974567954688507918) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805780631) (lf 117656670355500) (lf 114362497499206) (lf 10805780631)) (node (lf 103916399648939) (lf 6862999539014284247086) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 124809334931478) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 96766955749396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 1026922978682372154) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 9371864822732938641460) (lf 15369609413) (lf 15369609413)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 122060555862038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7379454317793767374980) (lf 3473755) (lf 14765293604) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 98959670804508) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 7896134317226884448332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 6936696424625011425292) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3539327) (lf 1044956072177893432) (lf 14027071633)) (node (lf 101716973740181) (lf 927840484519739436) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352149) (lf 1022425976460066828) (lf 14564352149) (lf 14564352149)) (node (lf 9224480056518695862450) (lf 8560117990604973473806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224881745549475850) (lf 927837189810274350) (lf 14765719640) (lf 10404224881745549475850)) (node (lf 68723570810925) (lf 8264979110216524578862) (lf 68723570810925) (lf 68723570810925)) (node (lf 23220338714) (lf 16845586458) (lf 23220338714) (lf 23220338714)) (node (lf 1148555360443678942) (lf 8560181044298291658772) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478597) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 9371972909123995729972) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 15235252284) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522863) (lf 8560136011600552755226) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 990906277566218266) (lf 90119)) (node (lf 810740302977712260) (lf 1008919575154917454) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 963872580610506806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 1022425980218163268) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812062219) (lf 3408225) (lf 999895885439959078) (lf 1812062219)) (node (lf 1433647) (lf 1008905279020367900) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551622) (lf 9371873843126332932172) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315497005) (lf 6789140486433576091660) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 95666437472284) (lf 936852081955291196) (lf 1812127763)) (node (lf 103916265447573) (lf 1144013269854748716) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836757) (lf 1044959917515800588) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 103363622961166) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 1035923580733145134) (lf 15571075176) (lf 18143888236557)) (node (lf 16980091067) (lf 7600977388355065577518) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 1130506871300915232) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 114359142055956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3162431) (lf 990893083829141536) (lf 1204363)) (node (lf 1035920284480454790) (lf 1135024762768031830) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 1144027563506122806) (lf 14027399365) (lf 14027399365)) (node (lf 860261) (lf 16846028880) (lf 860261) (lf 860261))) (node (node (lf 42334217805837) (lf 3506535) (lf 990906278371524646) (lf 42334217805837)) (node (lf 131403384938639) (lf 963872580610506780) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 8486466157483194499150) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 990895281510252556) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182728842672787832836) (lf 123151744991237) (lf 1044957171957956668) (lf 10182728842672787832836)) (node (lf 34638307680295) (lf 1135009369000722476) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 1044959917650018318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 8559964871516177481748) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805764239) (lf 1144013269854748677) (lf 10805764239) (lf 10805764239)) (node (lf 12617973936) (lf 8486511175887282241582) (lf 12617973936) (lf 12617973936)) (node (lf 193520556769360) (lf 1022425978070679588) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3293511) (lf 114359947362336) (lf 122887)) (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 7600977394952135344186) (lf 13893198019) (lf 13893198019)) (node (lf 909411) (lf 5903597691702104670220) (lf 909411) (lf 909411))) (node (node (lf 96216999387275) (lf 3359091) (lf 11811668016) (lf 96216999387275)) (node (lf 97318457376912) (lf 1035941170838618140) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436448785) (lf 9371954913417183887446) (lf 5436448785) (lf 5436448785)) (node (lf 1657384043480219696) (lf 14765096972) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1677910037) (lf 95666571690028) (lf 108864805060676) (lf 1677910037)) (node (lf 101716906541208) (lf 1135024762163740716) (lf 101716906541208) (lf 101716906541208)) (node (lf 118211661586583) (lf 16845537300) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338057388088) (lf 6789140490831622602772) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1297054836503805968) (lf 138547391594550) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55530505150531) (lf 7527109350565335220276) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764448) (lf 15235072038) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195163) (lf 120956345892886) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3424599) (lf 101166076067876) (lf 1646727)) (node (lf 90067113590792198824411146) (lf 810743593928343580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 9371909862027747311674) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 7969669056758351577100) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3416479) (lf 936849882932035640) (lf 3288604689)) (node (lf 31339638579221) (lf 1144040757645852700) (lf 31339638579221) (lf 31339638579221)) (node (lf 712787) (lf 9372081023002843512934) (lf 712787) (lf 712787)) (node (lf 2007219) (lf 90169483231246) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 139646903238700) (lf 14765572166) (lf 14563877013)) (node (lf 1126003273486385306) (lf 837765192095285294) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510288969) (lf 1022405086678351898) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 7674692292762348781588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013838499) (lf 1144016568389681157) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9298086853637220974644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 1044959920468590648) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 7674566195271317061658) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 118757591285786) (lf 286731)) (node (lf 1026919682362613892) (lf 1026933973798649934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286983) (lf 1135009369000722486) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 1022431477910601798) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476770955) (lf 3514795) (lf 7674674288259443916838) (lf 11476770955)) (node (lf 26941189316623) (lf 1144013269854748700) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 9298122895628379537484) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554371768524) (lf 747674508118507532) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12013707411) (lf 3624108037) (lf 7969876248729490063420) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 117653515976748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832672917) (lf 1022398488803180558) (lf 14832672917) (lf 14832672917)) (node (lf 2072821) (lf 108861181181966) (lf 2072821) (lf 2072821))) (node (node (lf 33537051025421) (lf 1144009971790233646) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576148527) (lf 9371864819434403758126) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 1022435873407041568) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 14899380244) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8560136014899087638560) (lf 1597587)) (node (lf 2751782949) (lf 1026943867054456837) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1135024762163740726) (lf 15638077641) (lf 15638077641)) (node (lf 860201) (lf 14496325720) (lf 860201) (lf 860201))) (node (node (lf 81000834017453136196747268) (lf 3441003) (lf 122060555993126) (lf 81000834017453136196747268)) (node (lf 1071953480082866318) (lf 1135009369000722460) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297806) (lf 8486511193479468286030) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 936825693676224524) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 125351036682247) (lf 120959567183934) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 1008918473160097836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 1022401787740766228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 6936669407425293664276) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966546583) (lf 102263507337270) (lf 14966546583) (lf 14966546583)) (node (lf 103366442483872) (lf 9298185929530488422446) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212121) (lf 124809469263908) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 6789194535126662774806) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3457357) (lf 14899478560) (lf 1171591)) (node (lf 15637749925) (lf 1144052852877934716) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921925) (lf 8486421110491804434490) (lf 44535388921925) (lf 44535388921925)) (node (lf 811051) (lf 5682263784414951669772) (lf 811051) (lf 811051))) (node (node (lf 13892706443) (lf 3506547) (lf 990906279042613296) (lf 13892706443)) (node (lf 3557187603) (lf 1026938369496236060) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573325) (lf 9298194958719975735382) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 8559955861018387841038) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 3624239111) (lf 8560262135479863541828) (lf 2214797333)) (node (lf 33539064422427) (lf 1135030259721961516) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116066455) (lf 1022408384944848918) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 8560027921910960783380) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455625232) (lf 918836587491065914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953940561512800755716) (lf 8412553066105004310580) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 827491) (lf 124809469362224) (lf 827491) (lf 827491)) (node (lf 3391773) (lf 999907978994302998) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646725) (lf 3227993) (lf 122056797044772) (lf 1646725)) (node (lf 12550758563) (lf 927837185984806940) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 9371954898024021098554) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 6493947545257412608012) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3539325) (lf 990899682509619256) (lf 10805715087)) (node (lf 31339638464533) (lf 963865983540641836) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 1022401787203895308) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 91268994875406) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 95666437537838) (lf 8560262142076933308496) (lf 7969822190145161576596)) (node (lf 33539064504365) (lf 1008901980485500974) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 1022425977399590938) (lf 14564384969) (lf 14564384969)) (node (lf 210015244697662) (lf 103364025614356) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 8338730055520019054755) (lf 927853682484691020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 9298122882434240004148) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074085041039229124) (lf 1022424880169648188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391789) (lf 747682204699901978) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 7969732118148251156512) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1144027563506122759) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 1026932871938015286) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 15235334214) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624270987) (lf 3424613) (lf 846767993571999782) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 117653515976732) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858267791) (lf 9298167931624653324364) (lf 114912858267791) (lf 114912858267791)) (node (lf 909391) (lf 7674638245168773726220) (lf 909391) (lf 909391))) (node (node (lf 14161207443) (lf 102263641554972) (lf 990906279847919676) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 138546787041324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990910679371776148) (lf 1022407284896333838) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007221) (lf 118756785979406) (lf 2007221) (lf 2007221))) (node (node (lf 33537050976269) (lf 918833288956182580) (lf 33537050976269) (lf 33537050976269)) (node (lf 1432179320012849198) (lf 9298086850338686091310) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114603743) (lf 10738229280) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 84672461881366) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3227973) (lf 10737926176) (lf 106501)) (node (lf 3288670245) (lf 1035951068658057312) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1135030259721961526) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1859804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112159649513604) (lf 3285391) (lf 6936804530807277813808) (lf 112159649513604)) (node (lf 3288719405) (lf 1008918473160097820) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412365) (lf 9298185947122674466894) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 107761535320076) (lf 7315726417) (lf 7315726417))) (node (node (lf 10256632912558071889926) (lf 138547391594524) (lf 13959299134) (lf 10256632912558071889926)) (node (lf 3825655861) (lf 963883575726948396) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 1022420479438716948) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 84672327663636) (lf 7986683961) (lf 7986683961))) (node (node (lf 999887088542466190) (lf 113258757996598) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5033746499) (lf 9372080992216517935150) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 1022413883576811558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 7674674279463350894614) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139269) (lf 3440975) (lf 6789194542823244169252) (lf 139269)) (node (lf 8560118009301034123428) (lf 102258474057756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386380) (lf 8265069188806141919290) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 6936642381429482881036) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3408249) (lf 14765391920) (lf 1187857)) (node (lf 12148170915) (lf 1026943867054456860) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 9298185957018279116896) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 999881590177972238) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 112159112134700) (lf 127556503011396) (lf 5972959257)) (node (lf 11584834534455803985946) (lf 1144039658134208556) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076770979996205891734) (lf 1022425977131155478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598770236) (lf 7674638249566820237332) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 15100813457) (lf 963872583899070522) (lf 15100813457) (lf 15100813457)) (node (lf 13758963909) (lf 7896125296833490157620) (lf 13758963909) (lf 13758963909)) (node (lf 1876195) (lf 16845766704) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 8560226081394077073430) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3359067) (lf 990906278237306916) (lf 1384601)) (node (lf 24741897609229) (lf 1035923578652311580) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 9298194943326812946490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1024109) (lf 8559982881516640485388) (lf 1024109) (lf 1024109))) (node (node (lf 11879456909) (lf 3441023) (lf 8560226100085774745656) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 1144009971319816236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1022418279878557708) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 96766553096206) (lf 1859795) (lf 1859795))) (node (node (lf 3959660571) (lf 837765197262700590) (lf 1044957173300133968) (lf 3959660571)) (node (lf 68723570860077) (lf 7527109347266800336942) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 124809469181978) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204511772910) (lf 9932619796) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 55528894341157) (lf 1026932874152804428) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 9371954894725486215220) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 1130522266342981692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 101165404979226) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 7674638256163890004000) (lf 1597573)) (node (lf 127005338443943) (lf 1026938371710943318) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 963883575726948406) (lf 13490512069) (lf 13490512069)) (node (lf 7047274597) (lf 124809469624400) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155085) (lf 3359079) (lf 936839987327385638) (lf 1155085)) (node (lf 97318524510351) (lf 138546787041308) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 9371981929517390020684) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 7969822179145682452492) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 113258623778844) (lf 118759872987196) (lf 1220629)) (node (lf 34638441930791) (lf 963872580610506796) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269854576788) (lf 1022420479036063758) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974935) (lf 5903633724897170210836) (lf 974935) (lf 974935))) (node (node (lf 10478020867438799912972) (lf 1026919680013271092) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685090977) (lf 8486466139891008454702) (lf 12685090977) (lf 12685090977)) (node (lf 17114587343) (lf 1022413883442593828) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 7969714098252183502870) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3162439) (lf 108862389141536) (lf 1155205)) (node (lf 7046832169) (lf 1144037459715145824) (lf 7046832169) (lf 7046832169)) (node (lf 614411) (lf 1144039658134208566) (lf 614411) (lf 614411)) (node (lf 909421) (lf 1859806) (lf 909421) (lf 909421))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 101166881374256) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 1144026463994478620) (lf 3288702993) (lf 3288702993)) (node (lf 6510223439) (lf 9372081009808703979598) (lf 6510223439) (lf 6510223439)) (node (lf 1657385143260479536) (lf 8560226075896518934540) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14429659287) (lf 139646903238684) (lf 1802302) (lf 14429659287)) (node (lf 3825639449) (lf 1144027563506122796) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 124809334915092) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825560) (lf 7969714097152671875092) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 122056126677134) (lf 123154362794038) (lf 122056126677134) (lf 122056126677134)) (node (lf 13624729795) (lf 963869282075590708) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1022425978204897318) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 990895282181341206) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 96768029491236) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 123151745122332) (lf 3154468899) (lf 3154468899)) (node (lf 114912724082829) (lf 8265105217603160948794) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 8559955859918876213260) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3187075) (lf 7674692312553558081592) (lf 5435957263)) (node (lf 837768498751226002) (lf 1035953265466703900) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008921229322190992) (lf 9372081019704308629600) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 7674566188674247294990) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 123154228576300) (lf 990910678565584966) (lf 12416393367)) (node (lf 103916399648923) (lf 7896017207143898185774) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288983) (lf 124809469149206) (lf 6510288983) (lf 6510288983)) (node (lf 1139548161054703836) (lf 7674674278363839266836) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2617548835) (lf 1035930177802911802) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 7896134304032744914996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 14765178902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3490139) (lf 14899511332) (lf 1138699)) (node (lf 33538124849165) (lf 837768490630152220) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 8265069198701746569292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 7674566187574735667212) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 2953019397) (lf 14765457464) (lf 14027202705)) (node (lf 103915996995749) (lf 963869282075574316) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832787605) (lf 1022431474018287628) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 101164599672846) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 963865983540641797) (lf 14899937368) (lf 12550627475)) (node (lf 68723570810909) (lf 8412553062806469427246) (lf 68723570810909) (lf 68723570810909)) (node (lf 23220273178) (lf 1022408385615937568) (lf 23220273178) (lf 23220273178)) (node (lf 3162371) (lf 108861583835156) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063587) (lf 1144026464464650316) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 9371981916323250487348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 16845865020) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 103364428267546) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p41237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be6452887ca5bf05a496f48c991ce232436e52f78a4e281297ac1c925d34ba43de486d90da1ebe47087aea5e70dcc59052f18fb20742902c10302711e6e902879aa5b7303c96d8c44901b236c40652ef8e16232e46d88cb0db921be469886ea5db1f543d1c8df0f454bae43792e991a61f62973c8a5103d4b961c78c44a5c723843cd52e182d64b7e07d807ca5bb0e4496dc39316e54b6607e807c8f2b017c3ca8870a5af21bc469885ea5ab013c15947df91a61f7a524ca47149201f2969c0f300f94b460b6807c8ee3192c3b8451f8c861d4228bc5170dca147a1e0c3c107721452967c2dd05b649528e7c74b239d208e411883111014b363a5872f0d4e1dda8dfc391250d21de2d591bf10ed485e3a49216a53b197432c8655253a1dda91fc8db10cd22ae32986bd247e22aa42dc88f10b54b2e8aa85e120fd4b263199186a58f03fc03e51cd82ee4732962c8311045229646088a4a587165c3bd52c18722487a478c8f110321db436a8352a57f471c47152bd91ce221a95dc8e310a723cc42946018ba2180295cc7230d361daa95bc3e50bf9493e446924ea56b1b9c16d851507a200ca959c687014e46f2958c44108ed4abe215807ca55b10ec955c4e70af51f1646f87c4a5531f6c953c79500bd4a96218807c902f220c40b52a389ce14b2950c69524c94a7e3c6876aa53b1bbc1b1529b8d2a1daa910c585230522c645886528eeb1cc43ba47878f0e239243cc4b90d851e3647888f50f1a1e1c471887924424a663218756a47710e4341923aa52f1d341358366a52b09ac338529381a612ba948c3dd08ed49964469265249d4a3e2778554a51b1b9c37d8518a4cb21dc3b5878d0d924992945c8f310ed493e2bf857d0c92493a944c8870b5546d63a691b4a50f1c9c3b7488d91e223d43c6878711c621e494347898f122232943c57f0afa190c942c6cd0ea1491e34a9246a507162c8c152818e1e146293fc335056a0e9293ec685246949ee27884f3006549e63a6877c86d71d341b5455990ee1e3445c86c28aa715643768552a4ef1a8c39383950ed949d62248447006549ce3a887fd24e31c8c34d876ca4df176435483fd0e661862936c249048617c2935c5d90bba0892459c8b30ca549a63c688ab0ca5499e32988e311e622aa3fac851111e1fd2459c8b30af621fe3c4887ea4cb238c3a852638e9a0e1c1b352618d06497e92d875124bb238c3c6887711e246c292dc43b0d421b24366876b24b3137c2bd525791ce21e292ac445088600ca26fc4df10f1494e0b8857ea4a348a447b524f8da61daa926c5db0bba00ca925c7250ed5213e460884ea49319ec25c8437014e115a923c7270ed5491635f924391ca239c45d5241a31622e291fc8f3117148f63838750a47723d43c3887911e21e3447187510d9a15ea91cc6950ed948de2eb870d0d1217c291ac7572467238c918c78d11e21daa917d0371eee064475a522d81a648ae13582ae8ffb4844478478b8f161ff23fcc7f92453236c451522784c20a52912c25b056e0a52456c8ad0ca518061f28600a41f1dc49078294a447194c43e88c1116146e68dc8770a44315ec3668754a43f0b441a9521d8c8a1944361828b0915486e13082d106b5486625a86bca42f1614387875ea42b15ec22b887711e6212a909c877242323cc47147fb91821fea907c7fb118223e2906c2230d56089a905c05304461aac8ea4795916e1e52904c3b90801181602986050546089218cc0430486078c105430f861e1b9c18c52078f5e481647087d6a40703840e341118222043c37e520185aa0d8a8ffc421092a13728fec5350a721bf28fdc04102ca01f28fcc60b084a47928fbc1e3041147d602a83bf08820ffa8c4c68b0c6d127e24f9188a3e705b421891eca3e31aa48f7c4410ce1479602991e4a3db014c123807ca3d7043409951e9847a0d02000c00f000208e40fc51e7821a059409951d7846e003c000827903f2475c16051e5844e00c420151e38a92150c37e51e18842124c27051df80aa109403e51dda0a21aec82351db8bb21d2c39786fc816700fc05951d98746431a8ebc8010fbb23843ee51d58486014c0f18226a3a70044003800100be0f9c3c7883f91be20fa3acc78d11c61d628e8c81910421e343c488e310fe15f42bf86cd0c861d628e7c6af0eed47361ac86db0b011d863a486890e1a1d828e5c42f00f91906320875911c61e3440c88c706a6193c36e46418c82191436e83531196236c40e51c98d6212ca8e3c8f310314716168872706b6470e8d3876ca38346bc2d351bf91e6221226fc78711e9136626c807509bd46f625b843708ad46ee25b85aa9037206c41087870f1223d443f876b0c9215fa8d1c687234546e68d38356a33f1d341c3919f0ec146de16a83168bdf175c2f751b586ca0d9c373865d0ecd46ce3de88d30f4d46c6350843b0ed61b4c2bd51afa31622123b1c7490ec546b62eb83dd0bed46ae384868506fa1d4a8d4c76f06aa469e47a91a591ce206a8d1c0a7050946863a48760a33f19741b1519d896e169a8cdc42b0c75466643b88790f1a1e1c47188f50ea218fc3b551978d1a1d242c48764a32b1e8c46f885ca32710e42bf51918ca623d4456c8e71159463e38086830ea51dee3a5877aa31b0b441ac518b91e623c28c4c3bf080d18d621b83e5090d18ce319807b0c69) (q (ReplayFast.packedGroup 6 0xf642f753b5a4ae4d5a9d9c8c911e94ec619a8310a75f21fc45753838d124e0a9d6c78711ad4eae0178400a7531c0c30f8740a74f095431d53a5910621ea9d1c5850a314e8615782b104d2089a9cfc52b247e21ea402c8050f214e760b28132a73709ac1b15399a72215fa9cbc11102654e5682890490e7a40a29c9c8e1230d4e469098752a71f1a143a9538d87ba14529c5c7810f494e2609d93878f721e0a9c2c7130bdd4e0e38685eea703160c1ee84ef0ada1c4c28a5291899e1104345858325214dfe3459290a6fb1a343af537ba4263aca9bcc2c5058601f29bbc6af0ef54dd63418750a4371a2c90d53738e62473a9aec68d0e1e4d7231ac4b70c694d9e1309366a6e30e1c3b0536f8d12485a9b6c70126d71a0c9ab9369a4261d429b3c3790ea64afc1ab536590b221f29b1c68d23414d863568774a6bf157c8bf535d8b121d7a9adc5370aed4d663c485a6a6af139c99cc4390af54c0e1f085fca5bf1ab42c9877ca56f07041d652b58496083a912c6550eed487621d857aa4371c4c1ee85eea40b157c39f51cd8496081a8e2c2530c7523ce356877c90af215c91f852a91cf096c45844ab8cc612aa470d1030e7a45fa46fc3b9080522ce21c88b291b7187c39f48d9887222c2469c2dd25692346352921c919f10e48e648cd8e524ada463c391238918d634e86349183174499c48198326206245fc049240922de2e89302916b094496f489f8d32489244ac38f2435178e2e785e2824b00e409245fd8ba217f20fdc03b03f507f601d81fc83f300ec0fc43cb807a0f2a1e4c03d07910f3601e83cc815b00dc05640af806e02ba054c037015102ae01b80aa816300dc058413b809204ea09cc049027104f6024813c826f012409b4129807204a205ec0470179030602380c0817f011c05f40c5808e0312061c0470185086602582188437012c10d42178096085a096c03902590f3e01e83ce843b012c10e412b807204aa093c039024d0fa602683e887d701341f543e7809a0f9a1f6c04d07d917fe2e885fe8fdf239c3f747cf91ce1f3a426c8e71099223e47388948f3323cc3cc486391e6227a422c8f310c5005e45b8016907322dc41c47e7916e1f9a3cfc8b70f3d1ea645b87a8908722dc422483791a620da3f2c8d30fc91ef646987bc8f63234c3d8483191a6210a407c831101d202e418880a8fef20c43fb47d390621f4a434c88f10d1214644788508fa3223c3e848b1918222c244bc8c1117d220e46d88d8900f236c403483d91b6225a417c82f107921d6417887490c320bc4304849905e2122133c88304cd20b6441882c900b220c40247e991061fa23f0c8830fc11e064708780906b238441a482591c220923e3c8e10f8d1dfe46f877e904f237c41347e391be1f8a36ec8d10db922be46786dc8fd7233436e4799918e1b72329c8b50ca51e5e457865284cf1fac133405f8f32017a3c8c79700bd1e3e3c8805e8f071e3c02f40178f06005a3c2c785002d1e063c08016a3730e4c351817704c246e22f2c5cf0bc90efe02a83bea64b176c99247758e961dd2302c2450c09482e121920aa41b014c906535581ee02ca936c5d724d9482602a9208a45b1ac491653538d42492a900c74d2401127e02a849ea3ef090c8fb51e78082479a8fcc24923f147ae02091eaa6a30234059422380a6088a112c0530449089e02982268457014c115440380aa100a203c055080d100602a840087ff01541ff440580aa10123bcc74b0ef11dde3a587768efb1d2c3be422980a608a2104c043041102de01f80b683df17740f743c38bb60f0a099c0410265035602780d48c33176430c414380a2050a05ac03f016902e601f80b88be3175c2f845f58bae17d230bc5d90c2d18562ec86148c27176430946118bb21842103c043040d083e021820e8417010c105420d808608321efc04507bd0d8e3a6836286cb1d341b243678e9a0d9a1b4c74d06d117ce2eb85f28bef175c2fb47678e921d9a3b2c7490ec91d7e3a4875ea4d7014c935534f84fa09e4746477f8efe005a433c8f711b6219c273852a812f025c338534d8e7e235c472c8e711ca1d429a5d0b50d7642aa9a4c2150c4242d29a3d0db21aa1cf485f53458dfa047499e53438cd209c413786fd268313d427b8032a67f40c488d85a5223d4cf63348667013a493299dc02f004e112a99cc69b0bfd0efe24783bf08014cde34081f705014cd602a8552a66710dc25b848aa6631c8c3928ccea65f3c2c14790a0a65b3fcc0c38e9aa6573d940c28ff6a65313bc28d53278892033c04e5325884610a41e15323830a064473a5321888212ba98fc5cd034a170a98ed18b11254c6e4a68945071e254a98ac5d10d3e1cac98a53198b5a4af695e88e4a62f07641d65315842a17fa14ac7f905294c4e383867d0ea51fce46087f2a62341b47b782ef21c94c3e0c58d66a4233d140c58e84a06b3d147f2ce8503163faa759c4e70af923c63a9921111e1216646088589cfb3dd47598191206939c640c8e7d03163f9240cc185032239c23acc7591031470e960839123854c3616f86fc913309841c7835290130bcc44c88c110114c2e44b88db0fe14c261178dc49147228c46d8856a60f230444c53058fb6073a981c69b0bf91e4e469879300bd4c0644b88db11d14bfe0af807ca5fb14dc29f81bca5f721ac3dcc8df0f71) (ReplayFast.packedGroup 6 0x558e0468366a3e317648f85561a3164ae28d6c7132359557ea9485e4aabb038c16080a925c62002aadd5290e7d4f2616c8111062d202e387880aa62f1db4325835294cf1d0444ec8831179202e9e4858714da19e4aa3836d242e1a245288a750c4e0e1c535825d0716299c16681f70bca22743fb880b05020bcc15a8335262d556653388bd03ee20f42f2489b90a2226aaabc24f041d55561658798aaa3487443f88ed0ead551eaa3870514ce0e2caa8555390a2230aaa8c7030ec229d2aa7c38b0ec5553621c8454aa971a5433c84c50d79552612e8352aa8f1c0453c55458d1a5142aa1c61b2a830ad435f553f8c36486aa9dc6950e36189ca9d553d8e1e1d8aa9dd5130ed954e60ec85950b9154de1e883c2a76323e447b9307110617943a081f1276154d63778310aa47548c47c553387ba1a2c2fb830d0a39223e44788baa937526c47b55318c4e1794a948740aa5f13bc2bb552d8c4e178aa95c6770e021d42a94c88f11ad23163fb88c4aa4f0de43ab55258c3a178aa91c8970d7d54860b89264aa3f1c9c534551d8cee1d42a8dd1af0ed55466920876aaa2f19dc3848750aa2b0f7428e544b8e9a512aa89d2410d790cce98a82151152203c199551189b2138c07984b2aa1f0a4c10b547981b6071a8fac40307fe47d4a3c550d8286045e08b81150df9542e04580ed0165542600a800d090a02fc1f387ab90921eaaa83c1030251120632a866308f511e6240865b08f1541623a84630ce1540e16d826f06d11ed60928341102e1ed2a80c40b0766049c3db83c8a54b095495254ff8bf60862a7ec0e1006e053c09687b30f3e4a9c00380aaa9f7057c1238346a9f300dc07287828bcf179c23383dea9ef181c29e8402a9eb038401b804902061e3c3d794eca9e71974337847ca9e300b40148182a54b009400e816d254953be21784e2a9db064409354eb820a061409351ef8e2a17da8c4c4250c1646248f784008f8721243e144b187660f22255c4ab096153a62d2917ea9cf18eca72c0770aed538e07f84e2a9c301c42bb54df88da138aa6ec1370026085aa6dc42508094c863569320a9b31b7c3768518a9af1954331847c8f6f20bc3db54d582d615daa69c6bb230d534603d807309c1533e30e83caa48b19dc92254cd88221e4aa65c343074953263888766a98f117c2378670a98b08e401d804902964a9aa61c25528b1530627d85090df952fe15982c6a97b125c06a54bb823202341af8182a9731ec43d354b782321bf2a5ac103024d52ce0f3820aa963090c11154af8bda18f2a56c53f02851e863f087a0a957023405a54a9810202fc05587a5a5c61e92a53c12528f604e2060c0810181529604c8182a9471b4436c94a18eda469e8d38352a93f092c1055245a48a1d42a4ed27528f14abe02292ae9aa3012c0248d50a937220c3a054998e3e157c29554978e2e49ec28d54958f322352a49d3010bc5407e06e80db203d524604380bea91f03a406f8edca193106420990c8a91b106471048df883e237aa45c88311ed52260ef81f8a90f350c1788db0a90b0e04a41c6850ead52063fe8756a8ff03d405c547d824a51ee3d787baa8f31aa4338547781da02e2133c0a704ce1e12a3ac6a30ed951ce40382f4a8e308ec953546f84d6473c377836aa8db1c043aa546b86ca0d9c37786650eed51a63cf87b2a8cf09ac1b5546588721162a31c71b0edd4d0e9a18362a8c319242bd545f8cca0daaa2ec7170df9483e351920ea8b71aa439983fd0c215166218863ca8af07dc38585e4a8ab0b2c465540d8e22468294ec387281a4a748d054538e3a232aa28c71107164682a17d42f06b1513e0fb82f2a89b0f4c23d544b85aa4d0c900544986be1bf2a23c7510ffa1dbaa05c7790ef61bbca0554458e2a17baa21c64d0af551060458032a87f1abc3be543d8d0a1d42a1dc3850ef6199490054398e621de2a1bc38507514efe38493bea7231a0c9c85435a332493a446c72702ee0e444465251a4a24c52a19c7330c2550c616a8364911b22343b7542f8ca215fa473c6a511cd50b61388366a85709ac9f8542986fe509e3848754a84b1e64471542386f247443aa918d11c61944a10d28b0afd507e36b88b0a5534aa40e3541d8f261e9aa0dc3b90a35506610a90a0a82f0f8429854158e024dd2a09c2d106a9504607a847aa81f091c114540d8dbe1b9c3bb940b8cca0d8aa04c07507bd501e2778518a80b484c2bf540387a21452a00c07109c54ffe16a8312a7fb1ebc3c753fb8d6219c29fcc2d50df9239647288f4a47b19f491e53f784de09c493d53f5811e02ca9f9c73307fa13bc2b68550a7e30e1490053ef8e5e4fb6353877ca7d7139c3928701246746642bd86430c9248cc3a853e98abe16a29f3d18b0af619243b553e587c214aa9f1c02905bd4f8630d83e10c214f7e87985271f754f5630886170caa1aac93693d504454f762ae873ea7b71ff43a953d98d5618429ebc1e7040d4f560f185f0a7a70ee41ff5359a6ea12dc9ac88eca6fb1d44471928b0af522be43488ae8b0f161c9be53d18d4e1cbc21184310c214f3e465887b0af54f362778514818f09b406382aea7970f7c28a53c98b0a1d8a9e3d047207e121477053c58492088a9e1c2fd02654f0641b83cea77f0dfc3a953bd87924eee417805ea7731a24386875ea76f218c46a43d98d16))) (q (ReplayFast.packedGroup 6 0x53aab29c11b0305594618391e6ac9f023c0488670ac9b00e40e887d70fb21ebc3c98009024d592e2f683deac930a4c05e564784865672b22c7d9038d590e24280beac830a3c05e560b8072582ab1fc03902a61064b05563d876617ec1f4563b8b0a54f2a44c4ef0ab5127601f80f500f91246248849d0ce14d8620583b307ce0f2441a8840894f1c043a944a18b324d82152c4a1094e19c214fc29f054a19c23d0c527027102be05787a1291158e613d80acac6f01dc03c860b0c7558461199610a95f10aca5752eb83924bac2b545eb8bd60c62b1ac7912c67205c1a0421b8fd2086ab18c03b029a012420e947090db049c436856aac5f08e41908340ac5b00ac06a41fd845e077c0fe562ba8f6049ab14c843254e00141f34095812a0a7c06a56278392481c0935625883e12949e951cb81fe472ab11c2a1044a00a406a5621807a10549534e4f810e02f240cc8191c9e062472b5609ac1206540c48ceeac3f149c6b0561d81264932b0dcd730b4a35c26eccd331b4237641788d34ac33036c691561785da05440925615828e584e0818136ac230c7c1a0560f912e21f2b00c5d70bb218845fc5309ac024c246d841f9802607e2b06c157029e34f2b05d2a70f66049ab04cd6b030e33e2b03c0830151527e2eb85dd293d368e07580dd1a4534de2c483de9a67368c69b82eb1a65368e17682ef1b455816079808b2c0711b405a5601847608d46ce55fdabfa1e3aaffc0e101d233faafec7af025957ee01080610169576618495d8abf338842d28e2cabef012c0238d18abeb022c06a4db79b6e37441188dc49b6f08fc11a8db6ab8f108cae355f39c3e169471555f19a7a169469d4d2d9a72149c69655ef9162207c1ac55ed909e115aaf5d5e91c8554ee33a953aabd3175c2ec95e2abcf16fc3af55e582724bee97d856aabc718843138adeabc3036495355a982b656a2aefc7a3017957763cd81c8abb71f543dc8136abb3175c2ee820aabaf175c2ec8ad90c3e2b5aaeac1490271574e0138132aba31bac37b85d90bb6155c2aa84930801573e72195cd9c621cf46f555cb8ca21602ae4c1771d65571e2ec85db0a6e100a485c90b121a01f2ae2c907121201f2ae1ce311c4a16946cc55c188ca56fe21383deab6f0104adb55bd9b62350c1778de6ab77167c2ce842d29c21382adcc05f105e0f3a6eec42701f211a42714d75a34a0d5269fcda10bc23772681cd911a0606440c38d3f2b1e35d2a6fc0f929bd082e126820a9abf384c71585271abd0b3e09082cf05e956de086808d249956d668581911a8956ce21d857eab5f10bcad5c0ff09c1569e38687668a8f01242a38ed88f2b1e542b555a38f22205c8f4454f8caa19741574547ab4e012c77794fb1dfe013478785470c163c742a7873d1e2d34ae17781331da126860f582de8a9f012c7778d291a56013478785470c1e153c08b94ac8a9f0134787804b1dde151c3058f1d0c1e569c6958d290dce1c4ca7d83191dfe3b9c39e8f172982143478689a11da1151e0258eef009a3c3c6958d290a9e089c01681eb2b56151cad18142ab570134787804b1dde153c113802d295a3c5cad3871329f63bfc39e8f1d084a18e2a56c1612959153e0268f0f00f601dc2a78f170a7e100c01781428a9f012c77782471dfe09242a755a9821604caad3c04d1e1e569c0258eef009a3c3cad5815f02c2568c77f95a91e2d56aead5871700963bbc0268f0f1a5634a4ad755abab5601347878423083e01e438b851b09de56b62798142ab5701e438b804d1e1e34ac694810b2b563bfc17e95acab570134787842300f601e438b95aaab6320e443849a185de17844d055af828600bc08b860f080556ae0258eef009a3c3c6958d292b56089c01681eb2b5b151c0a155ab9e2e012c777804d1e1e56a6305854f8e7a3c722a3c5470a9e1bf2ad3c54b1e3556963ec81ceab4701e403b91e4ab43091c113559f8216056c0a1559d83c6081aacdc24504a6185aa4cc4e72931566616d826f06c5565e0b18132ab2b18649e28610ab2717dc12785eeab23131425f8b86ab1f059c8f5552d8e0654b2860c0fd01fe0eaa835cea920d609ec860558d81ee03fc23d541181fa5042a8dc71b2a3616a2ac5c051009e06faac4c4e70b01561e393876ca46348c446a55858bb21ccca2e557f8a3611cc28c540d87125032a2ec4ef28b948ce39284e724654e469c89356aaf74f6c3b5551f89ce4df2466c5d11199484e9098580a6fb1d44909921ca4f31ab42cf927894a3551cabd8a7109ce294453c867726fa294453c86772af629c4a8f8a7b2a8e10ec53786ad2afe1cbc53b86212b0629cc2c9c5930ef5560e38f855f269956069d6873eaaff547c53d843b14de1ab45288a792af629c438f867709ce551cabf8a730abe1d44474923f1106526439f83e10c3618843088a76aaff10ec53786ad0b2649e2abdd51f14f61674abd557d8bfa1cfc1f0855d0aa155eea8f943914f555e60168222aaef227435e557587c212d425455738ba218843a093b7119955c643188e2aadf23ac44b86bcaadb13648bc556b87fa1ccc2a852f18f264bc2ab4c4b50c361af2ab3c6270e7d559617585e4aa3f547c34a876b11ea1e1ca958a7914a30e1c52895598e1e4682528d29d14f61a544058a732a8e1974339868d0d1229b45288a75098a189c35e93f12ab1) (q (ReplayFast.packedGroup 6 0x4a2c2c0577b8b02193446553038e52232a3f0c8a526051e163f08784aef31a9c39786129feb11047fa5777888211f2bbac6d9116151563909454aee7542c0dd5771814e1a1c1414f699ed23a9c0c8902caedf1a1c458576d832e40b2bb5c43b0b0121e634b8878aed30854ba550278c421afa7fac4cf095d3a867fa9027030e3a82a98c6752a615d9e0c981951cbd5d9621c8580aec71104949576181ee02e2bafc6550cc611dabaec42b0c795d6e34c86be90c3017c43084caaeb301541fd8032a447488c2c0575781f24d42baac61d19cd218e43188b899c718846715753ab2a198c1e1575180a2013c0de574fab2618ec2f7574da4da0892ba5c71d0d2618842ff93b70e815d26936919b8be2466c2fb57478b2a034c0dd57458bee564c10352938d624a4a329c4390ca622c4962887d119d496692584e724b15d0e04680b6ae8349a445c573fa0e209fc75a55358dbe54d2b9ed307112e179413c86beaa871aac15595430c255cee30d86beae7309ac9005737819612aab9ac67d0e0e1792b99c6272e63526ca314295842a0a54b8f55238d2a19d4a3186272a455cbe12d9336a34719fc2e781f704b60dec93487ed23455cb638586272e354e6621c9398ae57195436f8776ae5310e4b85572787560ea415a833514cf299c35f55298d021c2c313971b2a52515aab1c0a706f63a22047c0b7011e558ab92c627072a5c6ca459462ae470df412d82b723565c8699b87f711dd4f6e9ed876cae3f187498a5549859a0dbcaa4571d866a0e9ab8dc3370e421d02b7ac40f2de959360a7964ca31309248c4549d8bb252729a1c74d2685234e37d88d2ab0f19dcac3570d8cee5c32b6bc2532dad56c620a95b0ac4f053cb1356578816595a057c22f015d58a60269628a9fb0644a7e47b582a21ed290ac4392429470e39391c2adcb1074b7252f5820e4bd2b17c1492c5d48d638d9234ac83021cb20550981be5422a7ac14929e954ce0aa94788e2b1c54a9954e78862539a199c72b0665528e32394a2ae230b44b8856e180865b82b6ac1512da95a6e06f969aac73038cb1c564381be590ab1ec4172c791e860a687a0ac4703c4b1154ed829e53b2a54c0d9295112c620784b0ae330534a8354ff846a53fa9d4c71d27514fb639793ecadff0584b7f45e7885e179ab64c4252d915c5e21791c4ad670e24b59566382d6598aa4bc12f292d52be12794aeae2b0954b41564b8856592ab40c2492d0154b633a952c919b1a7446654f7886253da060c0d90181577e1258208a03f037c80f548f81d6523a460c723118122fe0a388be916f1c8c45b47ffabbe1ffa535ca5114d5025607880948a8f011c2a355f581da57d29e9c41f27a50efe21083bea417078c9055209883e48228fbc04323ed5c4e35880d305655c4612e839106a55c3e2e8919124e1561e4729586ad8b0b64b62570da7b6561a436c15310d95c2e0bb857eae13208c1ac57078afe5c1626f876c8c8b18fc32294a0a7db16749f652d184a24b42b81c42f2e03094c31e56ff8a82050ab7ec41901d61e0ab7dc0f901715be638985f4adef108424984048a27140428986fcadeb00f4026814d2dde58843d387bf017a00343d056f38e66185ab78c07b00f2088c0168142addf01240a68792a88b081ca228208addb08d42f081df03f55bae2cd8552854f09b41538096add3196c25756e78d6212b2b72c2412dc705643c956e1a3ee591c38a83d8adbf00f441b879300160f22b6ec0f726a146568ca84caadb700a4302964eadb3199433784b28f371e6c90156d7a9c646b431e56d585de04b2b69c0f908da52aab68c0f301a9472e12991caad9f026c04c8670ad9b03fc12982c6ad9703f427156c98c06125420056c7a4da089ab62c2d700655b0e0188208a963078ca5856c189365afe07984daaa9b1a0caa655b1ab620f229fcc74d27f15af616b82d924e95aee21b8454a84b4efc1659424ad731084200568ba922041cb4556b78f461ee405f94e1801a04da158c07529c10aa6158866505510a6634c8298ad6b17443499268ab4f1a24ad356b3a4021c4432e8766ad631c24abd56af86ee2aa2a92c6752a495ab62939114a2db03d49a8516184c2231a78acf1522da12148b05613816611e2a5bc1032c2552d60a394b48237046ca5b56a981025aa2b55c633235b1a2c8d656a981b202aab53c68b0be15a9620b92a6ad47077c10b56a1807a104c95355ddabba02aab4fc5a5039d5a76211807cad37021cb215699830e00dc074965b8292596ab4bc04d25e15a56210849707fd580e07c9602ad1310c4b44569385c20d02a4bc0270046006c0169496ad2304ecb47c7c307d55a361708128ad1746cc09b568982d61272b43c5f9044d5a1601380b2ab6356c42b5568382da0d1ab40c60b044d59fe2128402acfb11cc05a55dbabb6071a96cc0230036109c96c567b81ea02d2092c1252cf3481c0e3567781ea02cab3ac08301554bd60a492f5027159ce12a807cac57205c3e05613828e58acb0956718cb612cab37c08101b202fab36c7d703a159ae0898142acd3093c8ef5667821652b2b32c6ad0ef5598e21685c10aed533602694ccacc3006c011807cacbf079c16f565d8032008403e430b86160bec37e552f80e201d4a97565b80924aa21ddc3bb07bd596600680aaacaf01341d993bcacab0c1c9ce54eb829e) (ReplayFast.packedGroup 6 0x246c1da49278b3655aa2f7cab9125e24ac33c8439098a1af436184570b4e16ac317862d01c615a495444c3ae0e0e44a3188f711061a5436e963b232e1c844948927156e10e42f78ad70e06548cb99953b2ace0cec19c80eb098649643ca45ef8dba465cb1d9707156e10e433c839128c623e444b884f0d2a1c3c3449259159a17bc35e86bf09722b0cb878a5eae371c14b8d570f8d2a097415b970f14e660dc56c57078722518c47a91a50e420b440bb9706b13f1b743b0589d86760ce4954589b8dae15e4c4cc25d0cf622c21dac39128c623e498388f70e420b442e787032a465ccca9d952d119603ac19d833909920ed49de573d82ee206cb835711ae7a5c42c4bd52d2ace0f142ae8514aacf1c0cab34c81897e13146405895898a2f52c49c0e725515dbe214851c8f0b1a84bfb97d12ede23e20fdc78503f55f46be897f6ae0f0d6c32586512e0d5dbe36b976eb12304c403e588f878a1472c46c7030cfe1792c45c43b2e15615e92b857ea35312dc8d446dd86da191436e9857237d62269048556a37b157c2d351a9a35246f2c43d83715a5621620e8792b1070764ba3585791ea4694c2b48fda58a23f4410887f09ce1db43248580b0af0db4b88985714c55f9e33782ac8c8b1c8432253fda7fa04a2322c7010c89528e31088cca82715b4ab551a9830e16aa36ec36d07161b7438291a88dbb0e2c1b6839105a21c84a518883100e1b74272870f23520cdcb8d82f505e61d0c30d811f03e2157428c875d2fce620c8df88f5234a504cb96817714c1620e1c89808a3531c84168839130d2294c0bb91a8b1031314a9d587f8dae1602c3ec1772ec961ee3c4919cb0f30ff42ad5875897e169ac34c25d30e95dee0bb977ab0af0e44c2b57f78d421db2960c6a330d1191616883910c8a1d4c96097f6b0ef3dbc7a28189032a3cdca558e60b0eb1a548e158738e661aac309587180e601c41a3586f8cca5652c36c73307ea1542c35c18f1d0961a63508b96b0cf0e44c1f9549151945863519160b0cb09b406682aeb0c703340dd5861970a609c63c42d38baa0b4c3cc57fda6824954bfe8032b0bf19b4157527f8d2649fac2ec621116d616e1bd985984b60adcbb857f78c8a4f6a960c8e30c96471c96045ef8cf2186c31097f70bde12e41e296bab0af05dca0958558ffa48f2bc0c6272f015c3634a970cae7b189cb9e5853900e0bcac28d7590c31613e32a94d708fe109c270584d84a247eac25d13f1fbe0cac858584980e20b1ac23c3f707856116028804f036951cea3988e8b0870e54a3a584190fe23ecc105809b012518ac1fc3752e2160f612e91c2b0771884390922911065e8c18f8740b06f166c0699836a7c310dc35e93e1090d073603980c92741072e0e58059039960e647588e9114a220cc1a58378d62516c1fe91c92db212ac22082af085e538ac1ad7a1063e5e8aaa1c2692a8560ce310889525ce4c52c18c15f028560be21784daab0f1a54ac3582d82ee572eae5835ab05746fcbe988f70c8e232aa21c8e911c6232c9459442aab7189caad952ca81b0e24900865d28195dbe12e84372edd60a61248228b04f0854bd158258d5a167c3bd58238c4217f2c10c71b2535607e759981d89be492ac0dc69524956066b678182afa71dac47b97d311e95dd61ba825d0cf65dd2c0bc5d90c66390a99bc675056e515c985d30b266d605615a83350759604e166871b294160460c28f88a9430e4c35182612941603e15b9522b01b17941728740b01719bc157580991ea4694aa457a988765ea2c03c0d303796016974813cb0071a14c00c6a324695ffeafa81baaffb5d641e983c2aff71a843b557f98c3e2302bfbcac328b62b62bfac39328e95fce4769428afe3189c66a55a3847a568a93fc6212f4249fc35f57ef8cea22c2b11c2452c455fb612282c6afc75f8c5ec57eba23e44acbf4c73d21c95f9e38685f0afcb029c74d57e389722f82bf0c7310df95f7e17f86fcafbb010c0208316afb70ff439986a92b295f6606982a8afaf220cbd057d5896a4a4abe9c8cb24ae510abe8c4df2439528e40e97d08dbb528c36e88cb258a5f4647b9316a947193ca51429b81760a6a9dbc61f27524edc46057cf8d2a48d2be6c1bd0372024c06a57958ba210ecbca52958e961abc94a57cba09a3e2c0c88ec6af9316743bc57c786c219c2be2c44108f551f6081814728f95efebdf8b0e91e7167c47957c3ad9e5e22736c1971cd95f06bac95948fef5dc43fb8880af7f4dcc57555558e425552bdec6a70c215eee44b888aaf731a242fb57b78b3e4fbabdac045008617dabd9c61b28b55ec62e8869d087622c2a29c5d128a55ebeb2780b6aeeb5dd41ac57638b2a5d8aaa1c2212a855eb6345847aaec7133cbb157ab85aa519abd4c6a511615e9e02980550c311f9e10b87e70f7d409e3499026af4b10e422b489f842a227abd1c6930c421c742ff55dd810603840c395dca8fb51f409b57a18c421c743a0579f8d1617cabcec6970d7d4c0e2e89302a61b00bc018930caf3712e4b5d5799ad6a22e2bcbc71d0bf95e5634e9268af2716043288356af231a5cbc1578f8ca20d62bc6c08d03055e2e35884a8918b231436157898236060a36ac67b03ee189ca9885e50daa2022bc3c6750c4e1af2bc2c82d0f815e0e25c86bcaf0354b4447c88f0d795dfe12382a8aefb)))) (q (q (ReplayFast.packedGroup 6 0x19dc310934ca76b19dcbd195710ea1205640a8340a6d35c1475952218b2e1de290ac71b2936608263cc6970d322e6263bd821098a4702635c6830da61b249b49338981b12147ec4aad885e59ca0e6cc0d18d607345564c638872496262cd2170caa4b0a556caad181a488463548418f261e9cc7141cd8b2a073421d8c58839b303463581cd18c6165c2ca8c7910823162638c6ad2585313e34380a72429303660681cd18c6313c9da8886989f303426281cd237a318a606cc4f26ba2ab663b8aad18ee3034380875111c64a2c638982518b131c60e692ad18c52e0625f86770b4e4af43a848e5887621063509258839b07344208c6b113231e44728c710e262e0463b9261189e160cc604b8191ca31c4389884118d615b427781cd113231e42c298c10a2a313c1e298210cf212e4b5d88f8964b1c6c3b548e5964a210463585850cea2392592cc770cfa226463c925f0399210644c8c79170231dc0e698e90a4221049ae8c4e90831c6c3b588f524ae10ec47d878911f2216442784b726664ce48ce857f090e13ac2768567010e0fac42087c702fa4acc5924c0d8d0a2c920e6c1cd18ee2e0644c8aad98f2303439389e18cee1c043a888e323164a6a2f8c7130be1073662c81cd0882313c33c8435181a226463c872731d22784abb8c6a93c319e4262876b11f223d447d884f24ae1e2422b857f0b56061c55641cd981a31642cd889918f21c9cc748b250cf627845c09293096a63643b588f9112e1af430d862718e2486c0e658d9964a19ecabbc58511c9278633d870f24ee0e5412d82b711f2548c3f9889718e21afc36186890c36486c2f88c4f03e213141408c6b06da63620e6c6b1252661e421094e3039a138a4efc16b00fa108c21684aa91cb23942c8889918f263a40ec93b90b8e1724638855d096a1c6cab386272aed239663b88e517021c0444c8c790b2263a44ef89e10ea2238c94581d924be316406986b12ec6620c0de8c4f02e204fc21c85810dae49a412c82af26f2134cc77c3f30955239663b889918f2239493b8c0c91cb1c0447258eda9ae63ae2818480b1d31a5434c8c7926e62e02c73c0d30959639612281e9053a088aa6ec7bd0fca5372c71c081017963860b191eaa7fb054c08293fcb1bf1ecc09458dda46e2b8ac6dc02700e204ca9d7d35709ce4eba749c61f042a3a4ac6cc5850ec9635e00b87cb02f9635607b8478b0a746ac1be81f730a623a29fdc26b27f5634e0f896f8b1a30c6ca2958cf90425ca643f9728b19b481c09658cb8206582ac64c84f2a99605e2eb9816aedb0644bb6564181ba5902a84c40d2a1154ce0c49532a7e716349f954578d02515a9d8c703276150963849424b1670d0cc5958c7885e18f403984e2b18b09ec1795553aaa65e92c61c0730c792026340945703ee2022c60c4ef0ada4e32c5fd7cd01e206f2c5ec37106ea2c1a973c87925ce609ac5dc143004e0352c5cc42d09b562de3bc877b0dbe62d632a91a0af7b1cbcbde464f90f6220446592c50c9e0d62c59c24f061d62c630d973cb05701e4c1558af83d208aac56c6af258562ae1b98a52b1530644a5458a784960eba9f2c72f27ca5ef2b5dc84f2d75629625a95ecb1471a34a64554fa4ae4aaa388c7112a9d14be02680490a5d628634497b4b137189cb9e587981a64722a64c38b2991619e33a889d8c4e559c44e973cb05701c426e57c9910e169abc3d2bf10f15cf634b84bf0d795c4634986bcae1f0e3c5b2570db06e2b2aae5c68928a1529e43e8881258a5dd45ad513d8c4e2b8a874c3c50c364e0a44cc7312f9121e616888988f0b173ca4a95668dbb040ca53469b8cf221e22f7c697097e5e1a2eac73330f115e61dc83de876b469492b95ca840b46fcb8685d50b460ed41c8872105a223e447b88f5234a5cf4531825d06b60814b8885ef0b9e1c0c3408a791196139c2bc88b10d361a84b8742058e420e441da85d52e1a23d492b91a505a25cf4531878530ce24ec49b88f7110648fc47c88a50dba46b490d82050c3643a4569855f25461d1c191833511822b9431898a0a1d30ed447a91a52e1a1754390839124ae0b44b9e8a630f0a486c30d9867235a08141ee893b126e23dc44186dd227a43a43a38335314215bc89d50e989de1c5c2ae873b0a360c2492d90e90b362b2289ec2d10e420e441da970d11ea4694b9e8a6304ba0d6c47c989b30551e162d1858b157a4d5c3c28ad31592166c89e58a187520e9c970913ab13f1b5c99c589b8d2a626ac48c4bf0d85621e26286790d8560fe34a86bc966719e45995711ae7a2b82b87cae5310e2b22b86c7010722561a9eec71324360f7430d93dd0a2917562ea839128c623d48d283b52e1a2d3cc1f8adaae1b17541c887012e1e5c32af2c14d2bc913062608486aa771c5c28a851907ae62422eac39130860e44a3188f90d2a0ed4b838a6304ba19eca9d88c715c205ec0bc81d90baa22c421c843b157a4a4456445d5876a24d449c85d30baa5c42c21c7012b0d5c463bf87d50396365ab87c3792e1e297a2f7c72105a25284c21916106ea23e447b8ae10b9e1c0c34088cb0af217bab87c3770c8954ee381839128c623d48d288f90d2a19ecb88491b8cc611fa2f7c6a304c222c2261c7110ec50ed636e8391232e1a54a3188f911f64c1c42788970f125c1c261989f0bde54eca9684c5007a) (q (ReplayFast.packedGroup 6 0x34c2cc2c3c50a3536e66dc85fb1bbd660e23483de9b7b17642ed853f080536766ce85e11b795d56baa8ce48f6b0bbc3da4cbd8d261a5c65e59819b66375413d8d0ab22b17642ed991499c7189c2eb85d919c565fe35d8dd49c13175c2ee95de9b5b36b42f08e08b2fb0034a76561d8226587231bc4310c6d65ee21684e0a66f096c99b53a389de15b438793a2b2f32b8c30f8ae6a8971c5cbee944ab2ef163c3bc59758c422b9acb9c0e1029e06440e352d3885a4b4acb5d07f21b209ec76459678cee497abe4d0191d0a09ec81056e9834a460ab53d04d22fa16948ba5671a1a641e413d8ec0a8c31954b745387882e4e1a9acc61b2d4d4d362779280a2cb03540da50afa8e61d4a4e8c6830e021884ab793748b331954b384529a2ca013c02a85990a5227644e890af13ba27528b2c52913b216ec2cc9182a15f133c2554fdd8e024d324e8c9d10a5227642cc806100aa013c0338fdd13aa12ac2dd91829fbb120c25c84dd22f127768bc9169090a3c6a294c5a30b32018402a804f00ce157429489eb13ba55844ea84e1097e45e24eec5a300c20154027806713a2138c26284ab13aa4d642d345298b3215744ee89d728c2274402a80511fc245a4294933925162214be449dd8b3227744f299670e92008402780511fba656c37286f72f1206fa7eec59900aa014c028855d0e321ccc0e689b12572162447b9165215e3f7444185fb06461d1acb3c9d10b3201442ae97c9110e22149ac92572316275499c92b909ca17540e657c980aa013c2d3919d096a12ac4ea55618d5a110425949dd93ba2744a30c59900aa013c2ae946113aa12ac22084b50966169c35686a9110a55844f554618b321574c3a9359887601540288887110a495c8c5921d255646c427289d713d61cc42ad49dd8b320154027855d26b212ac4ea84b713b94d662ae84b513bb5184be445998aba659c4ec935913aa16644f289dd13a2518444384c50b4d518692b878726721b349ba49dd80aa013c220867732d612b425a85a71116221c44b92570f0e1d44366946113b965ae33b86910d5a1aa44f581cd24ca4ae447a88fb0f0e1e243ab85a90312245a4eec05500a6013c25684b50d7a186c90d861532d62772ab0d561039916662cc996732e3019c03185768b3365c44ee935913aa15742cc98f513d565c6344870d0bae1d249ac89d532ce27640318023004a019c2ae85770b3247f44f5997129920b7acb8c58918ee2742c3dc5a7110e57ee92b92aca6b361eccb389d90aba57ec4f2870126b2274490d861b32e21cfc46b8787122e1dc44aa59718e361c744f59969039957ee033848313b20184011802127724d7428389d109b657ec48b8183096e65b6760900d03163e1ac3dc48300c2659c03384e113ba1574c3d89e50e0e65b447488e31106462ccb789eb32d2073446dc71d11b565be3508b24b2db48f44ee587b93ba659c4ec806500ce61ec4f59969039a18dc25f861d22f561ee350996713b2157438d935d0ed62744c3d88fab2d718740e659698d4e1cbcbd35967b2ce16544ea59678b2e16444f588e513ad659621d9258b2c7108c21684a8b2c34a4cca19878b2bf0dfcc9d5669808659a2caec2470445656e02880550ab547fe2938fe0891f10848ff84dd091e19c2cacc2fd2b095a7602a969cb2af03dc07f94f2b2ab11041e89846a9370b54a4d595388764aac97c8600b2a35544bd4c6d72f514c0e1659302b29f0e2cb1d594da412154aca5c6a30d916526b949938b28f0e1cb1d522784a20b1a47ec171303d1dc634283810ea50ed627388fd076a0d6c47a8770865b0e3c168922710f20cb4b8ec2b506da5c72ca2c4e72ed5231633c8699056e2314bb859438842100a300c7290c0126862ec873307fa1aa42ea86fd0c32045c4d059418892033c259593f856e1a6abf7c5cf2fdd499e2e7867d24ce4c4a3acc75906b1190636b86cb0da21b64320593da58a23bc3ab51a78bb2175c31c48f1a60e515a364c8f10d921b3c8d346c98eda1b24478593b8cee1d4a98bc727262d64e61bb868504ba208447681770ea61b3c1ac593787aa1c4c10397452df2196c31d8425078564d612a8346b2671c5ca588223048e0c42c98c24f041164be16d826f06d564b61ea851cb2570e1c8cb46018d3a1802c94c6952af5649e16594429d1307dc74459258d064efac91c08d00650bde0f8811f05ed64860dc80930379647e38b804300820c52c8ec52b25460fa418e87c3026d646e36d857cb2334afc98952c9a7de4b22a1fc597287d481638f9204af071a5cbc159178c664612c8ac4250801524e33e9493247955f638e957cb22719bc23b5911a196178482f590fa75a129ac86c6270d320adc922590b840a30ba45bc3e10c3e22da90cd21925255fe647588e9114a220cbfc831f2751642660f976318255e0e3139782b20f0e4ca91590581d6039414159038c4e4852c80d1790b82413a9f3d28b27cd137e26f97fab1ff316c1028c249837081460d58fd8aba12d42e658fb86ea2c5ac7cc205153d6156c2a9820b1ef50ac52858f58e366084a459566b1e709748c658f190fa15fac74c2b5055d636613097a8b1831654255445b898e116c07186c2b133173c1bb989911d64c4ab82c0ff09b95aee33e937c824b053c0925673858e0eb2abbc3f70ab555c645285fca9370e141b2534d8e3a) (ReplayFast.packedGroup 6 0x5704a468d771b56143cb268d429b571bc470581910a1e350a6bbce370de2382c6d58d770322143c69a4d779c1638dcae08dab1ab61bc407080372dc652346bb96971bbd36ae7058e371b561cf42878d3c9b57356c37896e31c1638dcae0948d032235dc39e8dab1c2135de2eb85db083e0f7c2c195d69ab71bc4b718e0b1c6e5704a4685d92be657e4ce695f11aee37941208dab1c22237c2a594f51ab536ae12086f10322038401b85d70bba01343c787af025a5b54170820d1b5535de3788e0b1c6e5704afc99cd2be20644af980e1006e5b8ca4685a51bc609046bb97811c1e01343c787af296a06bc6ac57818de2382c2ec88df0a9653d46ac4d778de206447058e372b8257cc070809f0bb2586cbc08e0f241212946bb5781820a0134b054cf399e6576467b52d78832132c96b856a9b7f01340258dbeadc7055cb0fc1551bc958660749618ac0338b4b0f8e14a67b175c2ec8627193538ae54b8205154d384e31396009b97041caf24daf88e651da378c6f11b5e36626e4c25523f536be69481ab1c7d35262d98e3e9a6365fc72147b18bba176c027808b00661bdc37c81a703460472378ce0b1a921bc469887b09b2b19d4bc04d319c1634c42ec84832412175c31995e91b2738842428e149aa729f41028a7e9a9f245c10289109a63382c69886f72b821b8c6a785188dbb051c36e4d4f884e03f424185c109c134c670599830176011469880510216068499e4d319c16175c2ed842707be1134cc180fd090634c43ce96a91a9e3412698ce0b0a1617642419209084e660c0228d531a6135866e38a229a63384c6828d311c55354e21380fd1a9f16e42704d3181b200dc0b180fd008e02ec32f8669081e34c4b778d371aaa57648f68d4d1a9e077c6b08da904aa0ab46a9807d04f60a3c4a34d619a9e1f946b094ff051e0a4c6e44d3182c603f42eb85dd045a01f40298d3104124c22698c22d234d1ec62ec84832412011437586f70bae176c6c584851b1a364c21395c133060f7c678844d006e0364b54879d0f6234c42858d8f081e36bc6a585570a4e5bbc568822d0c4a469c6ca4daf8176014408581af267934c6375865f0dee1b8c6988519296a16d46a5853b33a91bc66a486f11c1636bc05d8e0b0cbe199c2ec8dcb2412237c2cd84ae9b97199c32f80bb095a175c70595eb0856176431c80bb0cbe19a412982491b9636fc156828f14dd1bc66a48e0b0de238946d7c5d70bb6109c1ef844d295236ba6e4c3a31b914d160a398ca9b5f660c6854d37881e5b8a378c3e11a9202ec32f8667096a12b43788e0b1b22175c2ed8ac51b5e186c2158d3729262b226d7c5d9158e175c562861d1b291bc670599d31c16352433383e10cbe02ec25a84ad0de236bc28181a50dd61bdc2a881a11abe2b026d7c5d9158e175c56286670cae176c23e83df0856187471a46f18cce0f8432f80bb096a12b47058921008a195c99e99d90de211f4ce746f19c160f84333865f017612d42568921008a4cf4cec86eb0dee1b8c37c86f1268a040406f80470a0636bc0d48e2a9b5f06a452d85d7158a17746a0963f045a07d41048daeb3b30f8437586f70a16042c2ab8ac10a1e38a42938d5cb39f1bdc2eb85db0dc64c3e1ef84290a31352670599cf1a924c3c6c885d70bb611cc1ef807501714c3e678930f0a1e36426a4d9cf1c16676471b850f1a916776721997f1c49352670580bb1c6e35dc6a499dd0cce570432f84ad0dd6677c2d999d4b3bf35040c58d04b3bb35dc28186eb0dee15440d48556b3b71bac97bc65f0eed35deae080450cbe199c37b86f90bb2015490488df267a12bc287854b023935267058e372b8235c42818d7301760114375865f0cce1bdc37c86f10dc612b46b784850a1e35dc2ab934525ee35226bbc1a91aed676670599d381ea674c71b59d7a36622faceac7770b41674e23980b8b307175c2ed84273305673ece78e3eb3a3387c2428e12a9271c1ca4954098bae176c0468473281259f2c91c0510226648ace7c1a51b316736705850f1c6d672e3d280a89b7b108c6de59c98dd61bdcce3c05100aa155ace2c32b12e151060279440b387059cce0c42d0aed66fe32b86e30ebd66f607c846d0171650e2ec85db328566ee5a080a71911648e2ee85db007e648a935c245054249aacdcc08301c602a2cdbc27f14a566d646b873eb3671f5c3d796d4b363022c9aa59af84660c8c10b59ad8566665c15759ab9bce36c41758df8b353013c02982b2b34f1afc921993ab32f17642ee8245044d4b56ccb80530cbe19a496a99978df2665acd2d91f1351668e0c290aeb3430924113599f8faa071a1b9c37306fe0dc463d437395d20dcc5584d579a9e35842fd8d56b33b663c5324ce3b326338c721599b9b86383acccd9991b155236a46841d08363862a46d48d1c5957062eb85db2b81370e71085fb1b8566666bf85fb1b29371e6e38e429c0f17642ee95a09b4f381c2f08da69b8f371c2fd8e16b32f4934a3359959c86382c2f08db2a49b05fc0c0924cae1f5c3c5e959938bb2175c3195991b31e2d6c53283791651663ecc78c7b07022ac2cc7c37706ea2ba2cc6d65d0165662e2188da8a61f4c3ccc4c191030e34ba6d4c253234d36966d48cf308a636926f7d9890ea533e667c8def08a637d2cc4d3ad2751643ec878740b30f0924112530fa61e))) (q (ReplayFast.packedGroup 6 0x21ac674994313ea016402e805b000a34041d18d8f1afe66646c583b30a4e0facb4888470026086a680ccfd13ea0e8c6a54cfd99da21ac67995ce99d31bac37b8ce90aad33b66768d0a90d7342c0728e2510d6035c21684e119fa342c07180d91a36126c6e74cfd99ea21ac68580d919fa344c6944cfd874633f467999971aae34146808d271a4217ec68c4d05b32e1be42eb80430082647c6828d0f1b72267c1d08d329a0b1be4c8f804100863714ade8de70646264a67eccf3085a1be42eb85d9332e0e8c67e8d0100860104520991f1386268cade8005078a17846ce8d3f06463532680c04f085a1bac37b92e129aa156c24d94d099fb00142eb85d91a22349c68c8d1d0646271461d89c30bc24b841258d1699eb27d46cc486b9a1627d44358ced0b8216ec6c84ced81ca3892435cd0b01ca1bac37b886b0aae15542c68cff1c4921ae68589f519da33d467e886b1a9616fc6ae4cfd9b1e16fc714486b8b46038c06c89f500b201740028cf71a2a36046c58cf324d60ecc293999907d620fc435856a99ef16fc71b4cf59a1603944fa8d8d1c3a16cc70f4ced9a16036407285d90bb6650c2038d23094a387a674c4212ba127d602e80d7000a038406d89f519ee57fc6748cf324d6341c67a8d1319fa0ecc2fd8d2d19da34d467781071a020fac3e195d49a03344c67e85271a0a340424d85b532f534d60d88d049a5f5a3c45f4d2d99ee038406d8ce903663412692c34d152133de06d8cf71a51344e24b8cfe9a1f00141e28da70bf6367267fc5d90bb65ae267bd9b113e933ce2178da894170ecc1f347e78fce04da4fac0e71ba91bc6116823f04761bc2002ce0b000a140c71b4929a5c61ebc50541d181ce074246fc0e129d651a45174875881a4a9a39cc411254d04b609687af2cd90016cc980048de3175c2ee82091b3d0fb68d99614800b00141168cf70bae17741048e07261100167058e370a1e001469e86f12c1a33dc43a83ed1c1638dcae08e1901d252346a18d730e7250246804739800a1bc47058e372b82583469e8e1901d221d401c8e2d1c2253343ec873919e521d639c86f11c1638dcae080051c3203a467b8335291a175c2ec85db2412107c24183df0a1e160c22684732c1a34f42658d0113ea064442f89290f251ce67058e372b821bc40e095c2800b382c71b95c10de2237c37880050b4a33dc7058e372b82523443a83ed02ae175c2ed873900721e3c02f92e30f5e212468783df00ea35546a1961b1a2652ac67f4d139c1e0644a7694f5025a00546ac82e107d653ecccd4d0f9c1638dcae086f10b4a11342398cff0322282ecbe80aa8e731bc40028e0b1c6e570428795f08a4b1e3c9718a2e800b33dc7058e372b82523443a83ed1a4a1bc40ab8335000a11342878d350a4a27d43c987950fb21ce46758d2d1a8206bccc481c88e730fb40ab833513ea1e546a18d7b2bd2064467e852719da06bc68245259c6e382cae0948d19ee21d42ed85d7000a11342878d351a760f7c03a83ed1a4a1bc40ab83350cbe199ca049477016a12b403f85250072350c3c98d6f1a261e9cb21452582ae175c69c8d2f1a1e1214b4d87a710de1e4c2b5803b1416149439c95309a770fb437881571c1657046aa8d3b00721e5269ace0b2b821bc4b0c94772bfd00167058e372b821bc446f8e371c165704a468cf71a4a21d400283ed0de2055c19a8d351ab627d4685878f25c628bc6b4850f1a7135a6ae0850f1a7634bc2428d0f036235026adce0b2b82143c2398d3b1a721214a3b8d0e9a6b38dc70595c1291a33dc692887507da1bc40ab80390f261f6469a8d0b08e6188499e4d358de233ce0c881d0945f061cb3a49f5807200ec01b8cf319d50fb67038dbe800b1bc40ab8e0b2b82175c1f68d351aaa132c42f8e171062533400283e90c3e28bc2c189f49aab1bc40ab8e0b2b82383c02685271c3e35640d78d711a86143c69d4d43830a575a69ace0b2b821bc446fc0d72c3257fc045967c87db055c2b5886b107e237c07480e72c32383c6e683ed24d6370a46fc56b10e24b5cb148e0e90eb382c71b95c10de2175c2ec85db2412107c46f848307be1484287844d08e6160c69a95ff10e934d671b8e0b0bae176c20f83df08e6143cae086f12be61694af8978119fd21d60ab856b25ae21d467f8d3b006e0644494805e9a4b1bc40ab8e0b1c6e57042eb85d90bb63884afc80e91a4a482420f88df09060f7c290844d25ad349637881571c1638dcae095f91a4a341c6d58e2101d2523470a804d006e4bc2692ce15009a1bc47058e372b82388407495f902ae52342878d430072349267bce0b1c6e5704a4686f10bae176cb718d771ab633dc7168e211a0e57e4074850f08e6350c1ef8039083e38540268d258f2a1e3cb0087af324653ac6bc4cf79c1638dc6bb8d5b0de25b8cae0948d0bae176c2878d251bca378c67b8d350b4a03a4239803907be107c6ef804d0f2a1e3c29387af1aaa53acc918d689a4b382c71b95c10a1e36bc6bb8d5b0de25b8ca468d251c6e382c28795c10de21cf470c80e91b41575e082960a9b5f00e439e8d3c9a4b382c71b8d771ab6011c39e8d011b5e34926d0ce370de2382c3c787af0e7a34f468094eb281235ca6bbc5d70bba08b46bb8241047608246d04d77845a17642ee8de70466089c6e24d5b9ab61bc40708e0b1c6e) (q (ReplayFast.packedGroup 6 0x1dbe0208045076e00d419498f50aba189c38184ef0a361c5cc10921524763482194c00100da01bc689863d076e00d402085852746344c21c86950652496450f43298c4e461213bc69518c500d600083b700860114036806f04ee00d44fb8d132df227ec31d867727d6497c4f893f313d900d6020803f006a007c021804500da01bc8d685830a2e11e468a84b50b6a133c31e83ff1d9264048c38f8f22aa45a40a780e10c5e595a13bc001008200fc021804500da01bc2ef82770b06145c23c85b50c7a4b2c8c342778e06173c1db871b04ee15742b6832911aa559a194c9f1076e462c42284e725461dbc3cc8329136509de3818041008a145c2c289fb27d619f43a889f124be23ac27789ed114a146c9f9858d0dbe27e445b85508003257c00089b3076e08144e7942b132e0cdc13b8703320528d60249388943718f42718a07807e0114765915708a645ea4ddc9c7040a50ac4f1495f84ee0edc4af89bb0aba63d24ddc703076e35fc5038a3926ea4fac4718a1b231613bc4938a3524e25fe44dd4a39876e0104022843914721c3c28d84ef14361a5492c4d7f8082011421c86a124c2496451c8a1b0e1e4ca26bcd19d146346bccb749c18e2e1c3c4d2495f876e09dc33fc67f0d2a189c26295133041200e369929a84ef0edc13b8a311a2628e43808d7912bd09de1db8803000201a4021804500de270468987130bee19cc271827713f6255c3808d79a87a35764718451a316608213bc03f008601146ae8695098a3b0483c914d1c461af422882772e8135a638d8041008a1c04a0a88e911c6220c945873f0aba146c27293389abb258ca0a8695098a55ba4e0c803000227dc034806d00de18f46ae480380020edc035806900860114036806f0c365be44fb8a3109c613144e0820513b650ac4cf8347066e43e2000d35d008646b400088031483189c5224803876e000402191ad1006189c1db8a0d1a5a497a401c61b008646b49f58627143e516c400c62114810006021806d00de46b431e8043210201047c8803f1d964d7400080411f2200fc7658937230e062c0c89015034a4142000c3b70d2a1c6c22682870e0219dc68b951d248a23a413d80e3046e0b04441880310021d043ef92e3000202b268bc70105e20bbcc8743b7876e35a44ff8d7f26ba010c8d68a470e0601b4037863d149a35dc02080431f224204a8e88e91106345c6bc4d69876e01b40378d691a2618f46bb8d8105c201ac03689cb068e0cdc8824d8180da01bc6b48d130c7a35fc1db8a470e0619e42268d7700d200fc4d48d7911ba4c1c44b988d329e28f427184c51d7e259c13d86c69aff0edc6bf4d699ad20edc52687011aee4dd447488831af235fe39089ca9af326a438b8041008a1cfc3a0855d066a146c37d99a49ad30edc52687011aee4dd447488831ad135de035806900860114036806f0c36189cb7c8a489ad30edcb8d89ca9abb138c262917a9ab7173c9774a1383ee558a1dbc3b71ad2280e31488f293e7157c38f95668c5301ac020804500de1b7c6ad43b79ad2357450987011af213bc0218629140e280c9b689ed235a0eda314cd5d14261c046bc84ef008635dc50d862926da46b44f94d779aba284c6bb8d7909ca01143808043076e17dc339937c9af335dc0358041008a01bc28d93730aed35de6ae8a130dfe1c4c9b983b70c53286c5038a3109ce5aea1dbd373076e283450f8d2d2a3d0ede2e7923d11d2238c476923f11064a2c3c48d771406157c38f84e7240a5264955852d0b521d0c46586290c3e0edc0a48109323935de33e923d11d6225cc4d4a139472284c9b98a270abe1c7c0218045097e619c2d38a4511165be438985f7112e186c339973c9ae721dc9ab4d718c365be26b7c4e72aa135a60208045239e4ddc36f86ed1aaa16bc28d4d5d80d60104022806f0e1e473c6adc6ed0e6215dc28d4d598d064e626abc6fb0a39355602080451a9b1b7c376851c9a971bec28d4d41814e05dc73c4d3f9cae3cec0c38f2e9a7b05547b04d3b81a65b64b894d3984fe252269ac9db1a26278a699c9c11a26271a696c67d0d0a2582691c7012b0534864e383371349347604080d93396638a68dd45706de4c2a68cc0a7127d345e17787409a2b0104022856d0a2d344e38698a09a23014c027866f0cc60aca687c0f12fd915e620f85789a0f05fc16e94669a0b03cc21084972c5a1002680c037008e578267ec28f058133de03980772ba602ca67ac0df2d4133b60a495da99d34ba40e3486b89fa143437e484785de3db210dc6df04364884558421b8e2e29fc37f87130e1e2aac55786270d2a19f438d929b11f248d490a93072ac9016667a821b19ee016410d96fb08da035c9a8950b19ea00141e286f70dc6145421684e1037e166cb3147b188da162a10dccf500b2086c4238ce9007e1ec2423c21b19ea016401f86f90bae177437187b110d6577c1d083151bb2175c2ec86331c26349c06f8e20843733d402c80d7108e5a140b186f90bae1774371821b026621acaef83a10621211e67a8059108e086c674c3a310d7368c68d80df1b99211e02c80d72d09086e01f85dd0bb6510202ccd0b00b2038c06c8d1b13ea36040d58dce80bb00141e286f70dc6146a02cc9f519fa0164ccb83a31a9635fc1958d8880b333f468580d913ea016493583a31a29016667e8ced19e6) (ReplayFast.packedGroup 6 0x354784801d00da000449f92cd044a0064034859301aa007c02080431dda3b94767828d05e20bbc77a8f05073a3bf24bcc66f08f5259e15b972e927f007c49f88e91106006c01a8a4d0e12272c19b87211aee1d0249fc0350036293400f870932be24fa2c9c0350b26007c4c98979147a259c00d8035149a19dc000898f0d3246acb9188eb148e225c36186bf098a186c4f889fe932700d4000898f056e259a4bcc01b006a164c5268001131e007c0358069007e0114036806f12f227fc267844108f6259c345837d04b646acb908a4892f3164c01a800100d200fc03682c712ce5f9449f496d80360004520898a8b271ab42c98a02803f00d44d48069003e01bc4b68979133a264c4cd88f3259a13844cc83ff134612fc1f2915c932700d444c89a892f325b401a9221135125b6000896d006a26a400e806d00de1cbc11289a30c764d244c9492da75a5c6a483c0350002263c30d861f2ef2261a00dc01b120e24b438b97dd129351443779224925b24b4689899f26ba25e44cb492d803601ac021806d05c224b44a4906d05de0d1c872494985c2287a496c2e1003601ac020806d14263dba48cd0c51d3609fc82f401b8716006a48ac191030a39ba400c62710011dbe385944e80370db400d46298c4e4cda00dc907253a01ac034803f00360064036806f26ba060c314890b132a25246a089968c53006c483929d0032060c3b7862926ba245448c89070e9e00044ba8d35139e254c21c91a30d4a23cc4e949199a260b34491892d123227da496c923059a010c0bb891912ae07dc7f649238002098412e8944923305dcc678358922b241c9ae929d1a2624b448c89150b9e1c2c1668a071132248a503c71f275d211e42390e305e23d8a483c035120e4d744ff4907806a241c4d48d13148e00fc021896703ee34647464979889a1dbc689806900da01bc3138a1a920f00d43b78d13148e01a4036806f2a8a18f427189ff0c4e281a300c2150c011dbe689876f125a00044c2803500da01ac034806f149200fc9ae89f70b0a355496f82c712c2283426e82b7014e12e474b476f9a260004035806900da01bc3b795c50c7a241c9ae8978920f0004313803f0b0a3b1405389448edf00d43b7963b329e189c1b689a9266e259a3b7d2170b0a355432a85970ef900d669089071a2600d4000806b00d200fc021806d0ede0d1c1638d15070e34cc4b0899f056e0cdc85b905704fe3a52699c0350e0634cc15b9725129134ce01a83952a451dbe3b7890713da00d43518d210e3601b40378d130c7a0e1c6b4806900020b1c699803f00861c0c33a862720ba299c74c90c305d634e26b4c035056e25323b7c06d00de241c689863d0e36348401a89ed0082010c6b482b70ede254c4a487030c4e0e4c4fc973105d60bb47a74d699a4200d44f6800100d201b41638d690ede641c4a94d6980da01bc4838d130c7a00d44f68d691a6a267c1c998089ad3010c313952320ba0e4c0fb89949a43241c01a86a313da0104021838b13760c3c19a871b1a2a34cc4a687030cea189c15b8a669a2b00d44f68395040a254cc078d34920f3454483800100d2010c03682c720bd34564f68a410069241e4f68035120e290615b8962934b062c7f9490793da00d43518041007e010c022871b1a2a3d7474d8a4112c6096c13f8907134a1c1417781f714ce35c45224907920e00d268ac069000201b41634a4193da19ec4b14a3980860114bda85f50ce65cea513c717236d287e035806d1427287c1a38a12943f010402182eb05da3d42509c0410086419c1788f6493f30b34a5049078d4627b44dd89c72386278a01ac035120e00044f6898b0d2a2514509838913f1284e0008035128a1a5448387170082010c8db89f992de60f44ba49078e2e0004020804306da46dc4b7820512e900d6000896d13da262c6898985006a07dc4a24035800227b44c58945000200fc0218035232e25e4ab18906806b0004035806900360064021806d00de0e1c4ba80352b89211e175884693e3010c022979e93830e4c4e049ed9aba54aa4e0c26132951b261bb86c8937701040218717070a46da4d9c38512a5257e1658d5a92bb4a6c3fe951c92b3197423d491f8b6a11e2422c8f9112e60fa3b7c9631a26258237fc043008a1a2c2fb46e18d2a1afa247c04926890ede1be96b08653061c0c28e60843709acb894035830605dc7f640018ede211400089c10e260ca452281f70e2e00d449b80a700d600fc021806d068e34847434001908a1c4c38b876f065200d4000803f0086123c1c683b70436276c5098994876f0edc000801b091e00640c1876f006a620c9309949123d123e13588450e261b9437186e10dbe0ca401a844d000201a437f856d03b216442a8868f091e172a45bc2af241a0aa237fc8450dfe0edc01a937511d64c1c9f587130e2e1dbc4cd8a1f12b2515a422c32912ba257c4d28705065225744af89a50002211451384e7076e22dc38d806b00da271c69083472e360b2c46b8de91191257e4dd83b692bb22dc01a8d69076d22de00088450086011430d96f9116e25661db93eb0c4e287a45bc0450086186cb7c832914812116020804509de15b428d476f865200d400083b700860114036806f0ede5be431d89630d2a4984631895927e625723b7c961006a10e419483b70d2a49643b79855144d))))) (q (q (q (ReplayFast.packedGroup 6 0x3846114822b00f600c420048578e520f9434e843b09ce215c243400180024b4a707c0012c39382e00092d49c0f00049264def80025a724efc00113bd379e000953a9bcb0004bfe4de380025f026efc00130a1373e00097589b9b0004b5e4dc580025b126e1c00125a136fe00091ca9b7300049fb4daf800252726d5c0012685369e00093409b4700049bc48b5800222d26d0c001259d234e00088d29b3f000493a4d9d800249526c8c00124f5363600091ec9b1700048f94d898002477a019c001006501f6000807c9b031a8c68d4d7f963a2cf41bc8a5a9aef3ab413d906c9ae31bdcc47800494375c6c50d88d49ad319f4381923d2ff249ca6aac74b2fc135062e7870b0596232269cc001085a4b1a69bc14b026d34d60a68527090a4b5a43ac04d10e9267e195899e925303844944ced820e33b2699c04d1a6d34b616a944a876b1c941da4d218cea5e0a68dc72526d1346638498528ab7166c2ad493f897224fa68bc74d27f533d60238cf49a2b097468d4d138e024ed2501c7031405268e08289a29417102c50540d188920342036c71700d900d621180349a1f0a84687422f845e5a8a67ec0db1c9d31e63989976955b13d4c234a4d89ea6552525c69518f1292606c98e2948f1c5c9ff4a458e2e4fe2188c71706210c5e38b831686271c5c1894a4180923f8251ec717276128e6331984e945f00c4ba946d58e0a1b52260c697098120263858808943f1c0caad4a1b8e0a5552509c70528a9283638d973094071c6cb9949ff8e0a5c924fdc42f2dad27de01e965693e31c5c9e449e98cf25e6a008c30d2c8d001e22996df0f3a02ac0038011003117ae38b85ea90eb03a443a49e388a6255a4edc36506ce1b9c32e91a093a70e041be8a8e91e323c447c49cf9a225b9a4e5d821263a54b24e3c061004202ca4e1c6550cb612b2402c231100a33f24ddc6df0dca155a4d9c15702aa1d0a4d7c5271e2926a67e784851fa918d69ab93650c69268e0c69616933f0a3411894dc862b1c5c18a499d84fa063ccdc499b811659ea4ccc0011559149601b8524932f05440c899b3240526567528ecb0e7a3b0a1f3c7a9108602fc00883e6932705441778340931f0ecc20583cc931705949e14987806e03943c84985806e03643c1498381c203a4760497b826e5e141cb49758e9a0b54ac2496f87ca52624b6c07500e618ea4b1c71f0d2e0f9431089618bfa228e45184868ab70004358873307fa1864c3c9941044249d49a081410ab5255e0708a2e92a700e401b8e50913b19d438f855f113925362af9566928b1a5c44b885909724f8249fc4370d2e121a49bc231083205640758794924758ac09e4907898a4d5c94588852379240633d825b056e0a023b7c2cb066e1dba400cf6f03223ab23a2c02b005e060a31cc0f32979177e20a83c88713024c0c14353807651c200dc18700350a560a6813881a309b4068809c80df131425c8c5680db0e248db4069a1ae5d84763404590424b1443f88ef25321602021c26b05550106000805125fd00fe06f8485018500d629f94ad005e100a00fc3212c2900767888293214d006e01b80e12cb5006601e845308264ef2000c035003e0104000829513d1000600c80410592647c38b97dd073a01b4000801d044601a42ef801f007e010c03792cd0c72006c16889751366073430f82151d26414c13d9088803701a400c80410592647c38b97dd259a270c19a836d00361c1c33e8dee8083006c0348707000201044b7990d12990106020801b06a60ddc0224353808a0104400801a808b0104034801b2626238c8e388e911060d4c19a806d00020074111870710f21c8448387408083010400d923d00d1010600c801f135e1c840008975006a27a41a9833500da0074111801b00d21c1c2e787170082011447588e9114a220c465971f09ca0734bbc861b0e8a157428d43538032006c0348707003e00040208043061e0d4c4ba990d13650d4e00c804300820c3c1b6801b00d2248c1a9801900860104187836d00da000400e8223003601a438385df006a01bc480898f12de18f4bbc93133072261a480c01f00024c6c00d80690dff1c1cc864353b2320d4a034c01f000201a44ba80450032276c4a98043056e1a6438b85f50c36006c2c9c701248901a649b801b00321c5c03489610dfe25344ab859310030de4480459390f201ae95f918e80d3164c00d8377126e000400e806d044624fc45d80190e2e00d4035806900da01bc34c82b70d7e28e430d8a492ef2200249fc01b0f0e129a49bc0190e2e00040218045130a47bc2fa86550ce62514000861b006a263c036806f126e23ac44b92c3130618ecb9e97b712f524de00d83770ead164e00d80190086011433991ef1a590a5616889ca803f26ec00c401b803226ec00d801f13f600044c589e304c2271c14a8879103e1fcc4b1896d2ee224da14ac01b13c6258c1ba8936803f006438b86ff003600044c58a4100362914036806f0c7a006c000898b0d3200d45268019003a01b44dd89e30446271c130838f2ef20a545254019927e007c00d80010082010c96689951326164c00c898b130e19dc38e8f911a2e42024c9c043008a17d4b9585f28033265400e806d000224fc9668225132600624cac93f259a01b4037863a9327450c14990b48b2724fc96688008033006403480010b26) (q (ReplayFast.packedGroup 6 0x4b5635892d4a78763643f54b3b84ba0b340bb835910463aca598cb3116754ed60f58226a7632a4c55f839115454eb61c78aa0a74706147c753999fc20c84881539180f6138a9c4c0790266484a9a2c69316952d0e12e843909ce15ec43e8b430ba21b649a28ad8a6f300b409953698e4e1c8c3928c2ca6cb169480653498e4e29529a2c1772e1261f293ac4c524e92cee59d8b28968709745a1416f83a605ba9a1c0f100f94d0607180e701ba39fc0d58e4a9d9f3d947a28f371cc23d5479481871d9d4cf6c908182a66f40a487d85a521f14c2e053930aa63b155c2cd9914a6372aa4548954b2482491a985c679098a554caa552ff909e5e92977c0ef01e20eb2974c4410d5212b2970d58b037e06e4077807c8d6b21f4440884f0fe64b1422b97710d6a5dd296fc053049201f296bcf8f030a413a96ac0d327414b4e59188f525714b46b1d8aa8a217213c92b87891605346e34a8d1aa0cf079c1064f7382361bf49f18182972b1a6434b869317293ac67b9910b1d62065c833527383460eaa837c4d509a601f2833cf73221641bc8339272a59f53a48bc52cb89722e4a963c5a10356270a95fd01322524af60c78ec8a5332adc25c8ac2a4f70e54535527589722ce2939c2f114a549c61b78375151e0e4453e526b84fe17845304bb9844e0aca3ffc7ff1771493e03a807b058d41ae835934f21b101be0378c4b097e311a8ddcff3201a1aec80a519981a6153a5a5c3751695464e610839119653c567898a491d813a2e32e865533512cee576839516112cc65988b3a9c5300f401d80371d15378e6f18c6f18720e3c5d54de39bc62df41ca8c089bc70e4c1c88b6e96af05dcc0f4b55964623d25a9d65d2cc2060a24ec49d004259da5a5c25d0d0e194a5a1c68711b12cee58c838f15ed2cc61c9839115d52c8e8d2925702ee5c2c2be86511c512c4e47d878923752c0e21c8679098a3c542bf4af385ae0822530cb1315e62d5c1028b2314c22d541c3870f232e4684598865d087260841b388f502e2615a530cb1315e62d5c1028b230e4e1c049199199249e2d0c0b8949b16062984a14837f11d21e3444192b92ff65c6c5a997b316752bce5a587311bc6473c5794b4b9686378c5799193315a2d2a8c9d19324d6167c59d526b9bc62bcc2af91cf0e5e2d4c42bc4bf10ad378e58991930b3a167c5a18b3b1bc6495610a9952a3272c4c9bb8af327de2d4c10a86330c42609c85a88a5281e08ac8fb88dd03d65c6c581943b06222c8c1b692e69bc74b345a94bfd8b564af43ab45238e3e48a444194530bfa148c39f4a2f86f62ca2385c1c52c690216385942b010a4a741c38b752c76465c61c8c1d232619e421c8699120e30c44ba8c430ba2188435e88bb115a096c58c470b810a1c2c94e8bc4935b08241a198a6810b651c042426783263a12042c70b253a0e1c935940d17ee10e426282670dde02145474267a7360d945b28b0702e24952042c90717e213bc26286790872269c4d589ad24a656641a48de306ce05c40c08033076202145ff8dcf04ce2d945178699078a0f546ca8bfc84cf19e421c89ad0d56156c5f4894531e1021633c84390ba21a4c31086bd117a22ec9149257109a22b4c1397a32eca115c04281e109da099a6f1c2590cca09ac1388b0716ca378c15b869917fe5e64361526ba81a0e1c385929d232e2f72929c2dd02fe0d9241ec703107a220c2f2874103e20cd4188470b870e1d843855193983a131461c43dba9c6019c1ed4c3f95ba131455f43dba49a36fca7183db2705231619b87210e85226e33c84c50d8d1c2e385889b253a2b8c1bd867b253a0e1cb1d919719b232742628439014e2314bd28bb110964a5c94592529137226ca94870a91374a7461f870b253a0e1c34099471872465c60e8aa10872029c31384c528ae226c22b470ba53a1c2cca38b508e174a7458c929d16ae0e1c38581712e5a235c92b919723262cd2385d29d070e4a5ca818af7066e1c2c2e786272e5a286cbb488dd09ce2d6444b8b492fb617bc59f52558cf6096c34c82b70d8622ec92b987f1159231612d88c4a49b01e4a0052458cf21314b885225859a356a909d76f0a3147ce24985a0a3af0c1410342c184f20b023ffd70f07220e545ae42c181ba08dc14882c123ae1ffa8f6c0e1030e33b23dac1050f69477e18882d70445267e4cf9644a397053420785270ad546de19081cf25d234da40dc177059a0dc4b85881b2f1d3c562d581872f49192634b84bf1e29191e3248647279d46be32d866308c6593cb3d4d2d870a34b23f3c87d11024b14bba400f846253743d380bd001a003c3f3519d9b865dfa871c3210279430e1d3824b062142de21084972d7d429e29b85a086b70b440bb835aa0cf3ac413f906e86ab1b6c1aa4fd591f6518a7e7d2170caa1df27a6c43924264dd270dc58b1c353d268d9966e9e771c3c28d4f2f8c12475278ac5a72f761af2784c1d503a601f2782c2b72eb53bd61ea812f00653bb6099802d040d3b960188d9107853b3e1918cec9d3300dc01d803d00723d3472984731e913a5e01b803d1d5a449423991109d2b19dca40981a9d27109c26e4e8781ee0b1a737d7e72dcd395e38493909c5b07642e64e298db60d62710c037007a1a0ca324003801a000c06f941d017d387e0a583211a6e58ac8f44e15820e05f2709c32328f9) (ReplayFast.packedGroup 6 0x225caa59197154502963fe943c80d71bbc03591cf014916b625f86970876121c95d951c814b01ac377922111e6226496687770caa514405285ad071e2a5c54c855f067516b6aa38a7314de29c42af8b808a6318cc21292092e9d0f6e966863286772a5454c8a9710ae2a72140ca7314da29bc538863514ed029654f838f14f101ae164867f071e0e4453d806b014a0db418082ff07162994574825d0d0a0a0439087010ea61d6447588e902e24c1c406923f11060f6c06685310c360cea298c94305ae0b6401987210df61bbc37385ad0bc6146c2ae87430e7e0c84cbc93d907c2373c2988ad48bc72b8c1e283b91dca178a2d6c3d50be90f6e390833b32ea186c0da81350e421bbc16486ab0c264f6410883e127fe0cc456a873d0a610cee57487010df61b9c39f855d0a32146c1e2858b0bc646b457142818cfe0e44052838b15d21c04532868506da01ac56e838f14f61d4c47588e9112e0a04571888312861c842f7894d30762b2c3a38ad4850319fc1c880a514ca0e2c574868506da01ac56e81d50e021d4c47687890742070417f91ad017230fcb388281084e138a052c67f072229942d6867f0722029419d83a30cf607040358add071e29ec4a182d705b20b543738d9d26c62ba4cc790e50eae0c844768fc10f1206a41ed433b8cfe0e4433d80a503aa074c0358add071e29ec16a86fb0df21bbc37a85ad232e2ba4cc79125218a0e9c185833b08ea35da2d6c06b0cfe0e4416a93b10cf6097405281c1071e29ec61f8add0dde10e44838ad50b56222c44296b515ce1aac4a2970c86770b644a182d71b3a070419d85ad17f91d1e2ad8ae68b5b1be437a84b5097e11ec56596770d62593a1edc5ab096a12fc9498aca8677250c1e283d107ba0f5c6e28ae300fa03343839313055223ac10f93072a4a2b9a140c5ad0aba162ca2740a58cfe0e4439080a5089a465c5748a6506ee097457486850e021d4c474888311d61fcc17083a9075640c419a82fd056a1d047b782830c5a18bca7e40a58cfe0e4453282d5276219fc1c88721071e29ec0358add0df61be437786f504ba1a1c7058ae9187e1d1c162976105020d3419d80a5061641e413f8ec0814b1c8442080a486770b549d8894305921364271842107b63734c3c8ae30b36173c38193af15a90296343893d128229ec05287ef0675210615a85670c5a226c45e88bb1106495c39f86cd2ec90cee6e090231dbe39fc19c833b10813706c4e8ef91d3a292413f87a320c21f5418199731ebd1fbe15a8d0f01a62b2c34b869b086e22e49348de1063e3702052c0a51d3a39fc18f80db1d22343c7254281987e2b7449e89410df61be437786f50502186c316862732ea499c57186ab0c260c2c1ed8d0f2056466c06d8f0085030ad4343825d113622ec3f7828103e246628cdd02b313a437a8ccd11b13f644aa3a3c9430df61be437786f50dce0e94a65833505fa0c2c1a29267233222f444187410e8e1c0c2ae8ae30a361a2491b919b07aa4abc35580c71b89466656e82d905aa1be437a973d248a1af45658ae70d22034c8cc9837303249f60a181b4a4cf186c31398dc9c17097416a93b10cfe0e44390806b0e0250541bb88eb11d21fcc44b88831c160eaa772d3d932f1382e3438add127a250415a8283014a226c818862d0c5e26cc9544de59dca00ca035c67f0722653c57487010e4219dc16a86fb0592382c565869700d62afc2c1843b1bca299412e998f0eb13796380834d06a2499c3a98ae311d2220c9ee406b8cfe0e447058acb0d2e3794ca78ae90cee01ac1a68351231e23ac6fd88d880d72ba416a82c914ca0974cc7806b06b1382e33f8391071e29ecca78ae90cee0764ba381710cfe0e44532825d05aa0b24574998f1c15379633f8391071e29ec0ec82c906da0e2c5328ae90cf609746f28acb2e8e05c4705d93d06b1379633f839114ca09741c78a7b0cf60e2c57482ff06da07644a182d705b20b24373875711d6238c42788972516471c1ac81711c162afc956979529022b545738ae30b22618c6f24e0b8d2e19ec25c843713d21af4c4c83c50c3617d4571467f8cfe2a847058a9f0cee1a541c98a6924be499454a834d14aa49f43918725153a60dc54b4e0b8cfe2a7c550839314d22a8433b82d51c164ec4bb1925f1529382e380869512221bec377926126ea318c54a88eb11d22a5c2ca855b114a220c7058a9c8cff19fcca78a988cff0e2c5508695304223e48cb8a93098a53a433f8a9aa9d310e487454dd8dde473aa5ec91706ee24eaa56c2fd23cd4e7e273939f2559528607b92269c171a4c310957c96272c4ccb74d179c16345a874c679112e213c22a90e90d7952760b480fd1331523631085228d9309743645317a38e462c1688391262d520621d869724cd51f638b97dea38709741bb91c2a4a3494493b547189de15bc28d5469898a10e436188bb24ae627c4564001809e0002a32c42729c551560f28206a8a710646e5544f8dce1bec28a544b82a6055c0ac8f38a883199c32f84aca83b1214b4d87ab07d150260498099055d17b62f696c32c95372602a84251b91500623496faa7ff06ec2a581b4a5d7055c97553fb81e6013c0b68998a7f317b48fb53f7946261d29f1c07730914f8625c8c4ea79f1ac4c7343b582ee0ed240dc25d059a05dc1ac882110fe206a9e4c69516ad))) (q (ReplayFast.packedGroup 6 0x3ce6aed8f1f02963ce2847d7e3097e625283dc22d0452420a82ec79d20b93f0e02580491f31394e01c803b006e394a7bcc9290fad3d6e7bc8f5a9f6f108c9ad4fa98bae1c4cb7c91fd0d8d3d8e7b18239048241ea6b8c6e31ae130f67d490e71f860c8c84f4c3b987a3f7461d4fa9a11e3edc18f8fa8a11f0c84195908ea1230c841959090ac2f167cafa4d578dce355ab06c65d3225571604394fc9eeb18ccac1806f1eda3cd41a68f74a61b176c98655b9a49e4f8c2bb4ed380923b4aacec63b0c66093cbdc4fa780923e9a80fc0e7203d555635793a09e7b3cf480f53c1829e5712832c149300a071a79ec0eb2aa902c620b85e1278202c23cec23f046e08f487e906481833cf428390428153020401b879301821e7415b80a8a0bb43f482e51f58bba1bf287ec22d2b3a420a82ec23904824172709c03b0bc2105cadc498585de384a060c9850f460302831c579077247d27d3c04d00963e9a769c04b008e3b4a7b1d063047643f27a7c053048a01f27a3cf4f1ec608ec7a34f4f847209047a753c1a7821e724f7c4c5097e27bab03cecb1f22511c8284e919d22155aaffcf7d056557f632e8269288957e607280d91e2557ce01c95fc9a7b512c69e55f181ca03a47425583ab0656f2af0c74b25ee0c2aa47c0e9291d576e0a8814f028e3e6a7d8cfb11ead4d0e027934293c73fcc74d89e32195575e029807ca10b077ccd74fb1a1723ec470990849de33bc48bd841122b93bc620d840d22d53b7e06c80e51de13b761258251061d39ee347829e9c97367c8e44e499c923b7406c8e7a9c8f392c76f80e501be391a76fce7f01b23b7a725c0e101d2036c72541ff83fe0c52ae9cd910a3a04743fe55d184860c52ae2c15502923c82ae0c04f01da01f2a47c0db1e25407e80f948f1de156f631097f0ab07189c640412d829e04b2abec24b04a20c52ab2c6770d8622ec3c3946c9c93038406d8e48931b26344e49161149d1b1e21885768d8b225c31fc6c70c7e1b12ab1c6770e02669aaadc8b90d7911f632c866b08f9544e0a79512812f09b404b82aca59756449658b8aaaab037476f499d8c7665a403e479f88d2592a095c2e11d963e44071810502561ecc3cf9607133a09ec84083052255458e2069162aaa7015420f807caa77009c0a14f7da76a475418b4f53829e071a057cf351cbe3d3c7a9808304f602ba058c27b0161267e0a4899e9ef3039c7938f4f1ef23df40a4823713ed3b560238ed4aa6303740718e46aa4b040c09d551382a6051c7cf54fd817e1e8cccf54ed8292055c79254e99f224c6c7f154dd834a5b62a23c14f319a65ca39cc04d0e7128ce519861d146d50b6148902aa83303e42715417820e387a9ffc013335d002e0a794eb1a861ecc005883907914ebe0a781852cf253aa98dc5770a424bb645f947b29694b46211853f02c215da95dc03d27794a1e2938a22a4cf0e8c18895df005259da861c3432185466e8358b30a333195c333847aa1271214b4d90898f56282a055c0e50f061e4c3d1879d2cde12dc05543038e2e0c0c37e5083a112420c11f82312125420e8449083046a42f2844c233048208f48445153a12a08c485f502b838e4bb405e50238f6e263a780c10d30313be6bb080b30d16593a772d8f9155d3a766f7843127b13a460d785509027091411141f984720c84b17881110261ee43ee81f9026d39c65e58bf107262d7a728c1470642007cb1583409c17494c0d28de1a85a00ca40ccd3f032a20626e6c7330aad37061ea80329a2b0b341b78d15302a20226bbc18d031e394269fce711a7d003e147800e987f0a44195800e94df45d4763845322a5278677b84852199269672684851d71253676884851efd246611c823d20bd001e20980069137246442bd34f1aed21064d28e9a8fdf157cc3d463585aa1fbc5548635155e01ac37795452b96514452b8aa3155619ccc408ab1239e29ac34c82b704b651a23f7c2d50c6a653c557463585aa18d45588a9100d64a1c47a87870fde505455147ef85aa1fbc55586fb05ae01ac548863515624a1c33b88f9112e245c16c86f90dde1bd43738d9d24361a2c8d683dd0c360bfc181830b049e60fc370851b096a0ad423d9689075d1ff61e880328fdf0b540358a910c6a2ac4393867d0e0e511a31ad4dd14d60b54548806b05ae18d435381cd0456506231ac6ef0eed178e342825b08761a942f188b110fa23ac90e86cd2879178e36b86cb26f901ae16a806b1522178c53583950c6a2ac233fc2151a2518d637788f3154a22649668aa724aa07322f1c2d500d618d455385e30e022abc1c5994f232e2aa44838aa28bc701ac16a8635154e178c55486ef24422ac4ca793eb155d178e03582d50c6a2a9c54887210dde157c33f8aaf239e0e2c558981b11ee178c91f88833076186c3a181cd0642505c9ec467f80d60b5431a8aa70abe1bbc33f8ab111e62e04552467f80d60b5431a9233154d18d616a806b15221c849b98ab10cfe18d416a806b07164b4416a806b26e62ac434a891705ae0b6437c86ef0dea608447c85e310b2189c3108aab039a1a2435593d90ab6373c1f08aa5019a09b4b2796cf097e027421a84868e8f1e1ca8e463585aa01ac9b98ab115221c8437386350cff278455746358c361a54548872107164d8cae591a115462aac33987032e4e076498d45e391f2) (q (ReplayFast.packedGroup 6 0x3a8606e814b001d39ce195832321d937867e48fad063e3eea681cde128212fe6119909a95e752a4763433b97f22bcc68185af0562595c283833b0b3e4a642c592cd0ec2539caf180b9208a402c75f8f8501c241825fccaf31a0616bc15885070676112a579cd030b5e65c472f96570a0613e42828507067605acb2d81a90d8e3edc9e8859f0356364c2c5946b0ec2468432a865b0cba51fc3bb809d1cb21bbc08e8de503ba2bcc94c95e31fae402c88c91351d7e452c8ad810701060d341d998d695e73a841d18af3041e39cc7a58bf926b539ce03790b9211e0dc47394ea1a3765984750818b1ee93a868dd9661031e062c7b34d038b2e340a73dcabd09722b226d6c0b91ce9340eb2b833b0b3e51ac89f9125202245d41a6806e995b0c440994819a09a44940c49010889702e440c433bab8e595c19d859f0b2e0e741d081670aee4f44283874b0aba5d84b3c81b32c4632b422593b90e220e1c5959043200e061c75d444b8aba588c0d9839d2cae32b40b38fb71f4e5d841d0857708121b1c72f82b10a0e14342858ea11a060c342fa8f632b721a3c6d68287019a0a7c22583b11cf6055476280e1030e3cb48034ec59d8a560c75d4e7ba086560c8254d038a0e142c0b381331a0600b4013810f2676081c06a8fa91cf559e6acf81b4ab8f595cae385b70b5e4c8c2189644acdb143443556619d363b2c35d8ec0ab8f595c19d8e7782ce1b1c2839322867759b4ae385af2cc25d841d085032cae15742cf967927060cec0d992cd2c460e741c3838b16560304656433baec2397c2ae839d070e0e2c96681b52b72473cb7f802d044e2cac06095e31cee0cea595d08f2b0632040378d1524ea2caab3cc5af259a539a48ac91520e559b6ae385af1cbe5984b36838b2d060eb2b36d5c70b5e598428182b12cae05acb2d86c727a2167c8dd9383017259b4b3ad2992bc645eab36d96d2b063e440c58ecaac5358a47ae5661ab8e16bc2c555c78b2e571c1d096570b3e5d8469f91daacb716dca6a5657885a16d4b26d24d0aed591696693a7075958a67c886bb1f0d26167d08f45205240744c29018ab8f571c2db85b50ae64b341d693a72645571e15891dd259a539c99154e5847a4aa2991d17521ae1aec8c25319b222436a8eec42d09c518de2ec85d70c6e67728edd29922e9448e7ae86bb1f2143de8238f87030a4032877d0a3204134fe69f904ca1533e2c826818520213ec68dd9073030a3e1a7abcf571f61428e7ae81851fe541ce8ee9020a0bb54340da4ffd9ffa141427c850323321bf27fecd712c513f9e17f93d69f974fd4a824f71948a58727b6c44126fd30ee3138c3a9d5f3abc0c88f709e6b052c73649798cba25e2798c2af0a9e25e2222c44501393a060a889f69ceb3a0473a8ea7030e3fe273ac1891ce933be8ea93b50629245648a80c10d7633ba796d4f900321f8c7e590a320e642148774eab9ed2560c82e4281abc60a02741ce5f2d0539de89a90a9063e43da72ad1231d0533be6778e771e6924567968915030e395273bc1911ced39fe19096349ce73ff47b6818b1d5524a6494966c9cb70adc52a40c1818239cc72d81871e6139ce0c281911ce503067f38e7f0316030285ec6570cce11da84fc6570cce11fa579caf30625378628194d68ffb36743fe8de49b4356649298de092b30d946d0895906cd2bce579830ea0bb410c88b81951d75415e33499ac9e671c04a8f4f2b9b8a0c4a788c71f0e421c746164bc7978e13145e64ed5ab3200ca736c323001d39760c892989b27012476a479da0ba1e7482b823b2179347675d8d1d1e2135dea3e909e9a7f4c8c79981871cb9349e6c98d269033206469f8d771cda3caa796c9151e59448ebb38eab03223db2834d5832abe320272fc07b29c91d5e67095bd0cee4c643ab4cef830a061c72f4cebb31233ac0c28cee90d741a443550d18e96176439791db20d30c04b0e4fe984a64d0a73ac1951ce93a068168e81031e3fa271ad5c72881387612293b49b5b11e426c8e351c3a36b46404281a5320a0483490d0995b4a6461e833a990332046568c810972324a7b4d04b1d8a06548914f43ac2602d27a0cf691e863d02817c705119266d27b4cf69032a064c72e4f43aeda3a02741d02f1e86065c74153c18c4e188464d4f39a7823ce2b21c74b2f8558b60b0950ca5334a6426284bf156558ae2118404ac53530423c561d82ce4e5aad6c1610aee56b4909561b811a594ab0cd66b037957be12e95eeaabf19d4381955f2acd32f634a8cbcabb70aa415780530cde09a41368de4a9031c4cc96530d84ba0ddca404bf997f24c3489a535b97762efc4838bc0a61b43dc1908fd6a40f12fc5e050dd85ba00ca846cc37097e30926e0cdc127093ed67da90dd0656423227dc4fb261a0f7a5fcc6210c4e2fe2875c02d04553bf6ac192cb21d642f41488efca3eb338431386210cee1c04664951f196942e6ade86270c4212fc65a5069a26a0a34854428b84ea0a2c68e50619ea6481ca754f4b9e9641847b382ef20d12cae5958b2f113a2cb282cc1612cd53d2e83082ed05d63d2a7abcf5721720bbc82c4b338cee19ec59950df8cee55bca134ce18c42189c6704d43829e350a830d0611ebe0bc486f4ee9809a012c0238ee8a1cf527c12593d70df9396601c803d006e396284fc207296647d276ac04d1da9) (ReplayFast.packedGroup 6 0x1de437686df025a62dc0b581d90aee162c9094801900240c277ed3770ef2599436f86ed1df904b6007966502590a0621685bb2c9904b600793770ef21b7c3768281226a3bf47a1906920b25f340de98bf00e6035c15892ef2c52499c83985a32d060b840965069801e4ddc0dc81bb02c2050c013810101aa035c15880f10b4658a4933962720e53bf69098efd20b25f348fa81bc9dfb06e40dd933b2b590a06007877b0caa1de437686df27de4ddc2ae816b2cc60e841cf81d90aee1b1cb3096291cbe10a490993850452162c140818b2376068c1c596290ef21c649bb93ef22f23bf483482ef211d499e9339072a6b740d47adc3291eb63cda99dc5c9261f03cc26e51f581e61724158515b8ef61bbca2f5119a2ae114c76550d19cd6064479450558cee19e455e4e49847208cc82a46378c6e392282ec5bd0b82535a825c195032639827a1c5bb09b13aae20b8411228d39560a781551ec9247e8088f8b03163b1a2fac07329a23dd2057c65f29824172007c00f015e17d42cb850b011a141c15899c31e8517d62fa80af0a0e142c48f89148d1f10b423c45f5801e17d4a558597056117d62cf99db1caa1cbc2fa8431238a596cb2245f59caa1dcc347800f015e141c397850d0a16595c0d28597209617d475591daa097563c18483a88d1f02bc286850b001e04340b38133061a17d42cb800f015e059c08681330a0e1c440578167001e043409996570a0e1d2c3479323303250acadc4e55815e1d2c286886b0b2e003c1588e5f034a473c16383aa8583515433840af801e0b0405785af05624d42057c00f034a165cadd8e55015e003c16084290aee05b48194e558b2e003c15894ab0583003c0d882c096573b2c82881911f210b0659585972b76003c0d7859f034a4b349ae94e724360ac47ba8e550a0625e472f844d05820b8482590d1073a57fcadc50d1a0e65984b149267288d412e72f8cef056656e41d64e55ac56539c8c2862f22310b06b1594e71cbe5a0c10782c09657165c00781a5226a4b3482590d12cae167c3a2915b0a064e0cb3a91f52016560c595838b1ca9412e00781a50b16595c8255267acc20644b1451f5a0a2560c823515b8e1e4ee43af86550eee1bb49878d4ca1a3165c8685135a59a10c48e29644a247246488251199d8e41347ef8f8b1de253d2868c00f034a167cb2b929d0b16397285ccef1291e4bc284dc0db01c2393282ec6fd09f2246a825c59f1cb941160c88e9aa087060416d8032a0675b741d64a0f946612fc507861d14213abe7579032a03f411c805cec103223e1a72ed04d1d8e45d472e8f8a801f165c0075007886218ec12796aa9fcb4b34aaa4fd78d7645327ddc1e904453ec60c281931ffd3ea60a381511f753d2e22096e69d9f3d2c86d4e77a0e646ec7d8818522452456ce1850b08f118de073953089fb0f74345958c86773b3c7c28fe48257062c0c68eac815f5d7c6a68776801f02bc00795bb0b3e0cec9ae844d259a539c90d812b0a16141cbaf84792b3e1ddc37784fd2a1606d227ec50b02ce58aca738e5f03560e8c9338133005a081c160d1f5210245ec8b5910522ae3c747f182390296037c4fb412b86764b34a73921b0b3e58ac00780af32e20ac49ae844d02560ea46e1842923ea3e4480a905122d6455c0a78105030a5402095c33b259a539c90d859f2c56003c9ae844d2cb606a421491f51f224054895916b1fc6455c0a38105031a5402057c33b26ba04ac0b3857727a21b1c28683d9001e397c2cf83ab074e06ac1a382e1061202ba095c00f1cbe4b3409586af274206ac1d5412bab764b34a7391bb0676486c0078e5f0c6e0ac42cf935d0e960b0436f86ed0ee60eac1d3816b2cb60d1c9098fcb2cc247d489590db031e04aa160c33b259a539c90d800f1cbe56ec158859f26ba1ddc7ba961707560e9c0b5965b08525d7c27c92cd068e0b84af080afa3ea44ac86d91431e3a0b04840400fab76397c19d800f0a16143428384fd2c1a5d7c23c90d1015e4d54014808b177256e2057c00f2b7639da007d5bb1cbe0cec9ae800f0dde1cbca73921b015e56e4a3783a1073a0e34170831519de0824014802d26aa5bfc48a9035018203a47c2cecf030a3d6e0c88e78922b578cb0348df9d963e4482888df202902be19d800f0e5e539c90d859f2c561dcc37686ef2b7665c472f82b1089a46ec05793a1035606cc0669073023a1ff413482ab23aa0eb40b68d8d0852542cb30891511be578c7ad40af801e1cbca7395bb0676486c3b986eb0dda1b7c72f82b126ba11343a582291f0a0eb40b68347060a15dc17092131f9641cc8dd9661122a237caf180af1eb93e1672f82290b3e58aca7395bb2cb606a41cf8429210647d47b3d10521b645ec8b591571fc6052c07589f6801f0cec00791cf2b76397c158859f0eee3dd4b0b81b502c23d9c74196729eeb63ac51c4f678e2e197c3a5857708521204b0b905c801f473cadd8e5f0b3e4d743a5816b2cb61ddc0d481ab073e1b1c9e884290cbe0e8490d82292ebe141427c8d77210647d47628f912286436c8bd8fe31e3a44140a3831f01d6003a7b1cfe31f661aec7ec4f4ba11617ec8664f3d8d76450a48dc65512353cb680f8f3c9a07198c32a80fd01ea340a750d0d3215643e47ec8ea11e253b1682a8f55214242547d68ebf85de394275dc0dd001d)))) (q (q (ReplayFast.packedGroup 6 0x3e440c896be801b039c0a4804929be119472c844d047e5b0cb528e611ef6105c3c8878f0f061fa497188350f7204e40068013002a02b4b1c83cb056e3d4430e91f704323d52b52c149009222fc0c887bf2d4a3adab61c0e70292537c22684652d865afc73056c3847e039c0a488bf091e1ee420b87d524063adab5fc1c72cb31f543eb87b925c6596409c56bdad42105c8bd56bb820e33a409c55d5820e5752b5cd2fd09555ac60f5920cad5714dc70b56a39c7259b2b4bc68b2eed5786a2c95e10c6559ae68192df24dd597e319945929a25786124926eaba714eca69400781ca001a821c17f208534f60a78d3ca68303ac9a0409b8136060a871c14921c53c1633d8f049317043c4c555078cee5cf24c9c239132543f60a395069c6b38d487e50578cbe415aa92c1472a4952062789480a9db053ca7645ed849e17b28d7c66b235d475e12691d69c1f013c7074aad888e2ab2a8ac6db323920160258804a85b1c24cd1541989e264da4d0c59b13414ff601c93fc88b719e422d47858e061e124b0c69d12c1006607280188a4b038429250af8e1242ba4e8c69313a1377e3998ddea7f732cc25c8c98a3b714ec8c14f799d9209ec83f4f3d8f7222fa23ecf3d226d0d761ae847d073e0c1c286850b2b525944b3a81b90b3614e4b2690bd28ee39b682e91da88fb0d741cf847c9cbb40fc9b0903c88fb0d742b784ef08fa013c0b68e6d1ef2530c12a95152b8201f40658e5c9ef30d7423e93231cdb13bc9fd964d01e64774a2d844d2a2a542c6b8d7cb2bc63b2c8288f911ef265ca23ec35d073e39b423e96752c2e35c4277835d29764c8ca6187131c721bf29e8d87126a139b6736847daf9611f286ec48328b6578caf08eca9cdb5d5cb3a491b837a5d44089803288fb18dc89f8ec71f16413486b8f19029e50b21aec47d06ba143471c8e3710d514263a499bf10d50d762b7857106ba59ac48d850901ea3e2c87f932302a24b7c736808b016539b689f90b1063e435c146917501d65a4478c82a91cda3f7c0d4853f13ba2daa5d7d8f5246a2eba830d35d0171142648d966b209a142483050cfa6ba51da48dc56f09de0d74b3580f91bba506428e8d5726ba1c5ca59838c8dd34a648bc450981ce03a4867435d86ba143471c8e3710d611f629c918288cf198433584b2888b1964335847e86bb59ac2b8856f075a0754233835d2d2e3e2c48f96912636069c7ef435d875a0d740d5918286bb59ac1d681d508ce11e41e8847d29e613bca8a935d1ae215bc2b884450a1201442a0853f028201f41ae8ffd27a21ba46e2965f04ad1426b3583ad03aa119ca79844508f20f44284935d08fa13bca8a8d710ade06fc8fe93230dd318f403290dc88cf35c42b7857109de5a3c271859b26ba5454ac5807d1236125c0d380cf2912175436f86e90dde353431995d308ce12440f481e504ad246e2cd958b149a11040df85410a7e5b6425984450cc2246c86e94c087771c3c9dc875f0a3a0eec32a8579095153a6af194e8ad3b295c1028a54ad2f45d448f9298ad23166c255853f037d5a3e216968581fa1382b3ec3c321b959ee3938a7caceb06d429d81baace73e1c83c90f9226e3afc7ec55bb9f1e56ec881566ba30606941d64f499d8e3e2c78c8fdf1e9222fab2dd0c71f660c8485f56579f661b747ae4f578c16384272dd299187a3d5c72d8a68ac9b03cccbd5645a8921d241c58f72a1fb199c32f84ae8f3b43f43ce562b8b3612aab0bc5390a8206f2a24c74d2891581e3a6835f1c0e1bf2affc8bf0f721f547a9542d810250b27ebd1571fae432a7d5c321063e3eaaaf0d4a91e39571e77094a91d0941867c5904d2152418480855b9a2063e3cadc95bb85de41fa70fcf8b21fe435c7ef913f202241f408282ef1c3d56e688190d920264504a0b8fe0a9a745e4a6990d89d773f847c791031e36450486c90b3028e0c8475d55ad9e3652a47644af395e63c62447c6b130165b9a2f2c88f0bc954563899514921f24f448782051225427e086850b213e060c435809b0cb211fa6a7cd4f1285555691c92410dc154c632a865d055554660a78126a9cf19dc91a435d87a2530416d82dd06ba111401954d78cee5f3a85ed0bd10d619643358476a9674fd41b554a58566086ca52547d8882270c23b545f821a563c16a8182a88f56a40da53d180a607ac3fe53a1845a3d1ca3e94b2a1bb37141c6992f21b94ceea8c86c2a64319d433d8a60a61f494ca4d8132a59300a405951f5a7ea0d9a82ed04d1d8e061c808400f801e141c82e5123811a04340c14f67a2463d9a681c4312e9e18ca096c42d261d003e0079665001e04b468191f51a0604b40b080f52d0a050a8fad37720b25ffa8adc4312389417600791829a0704b40078d0326ee5994afa81bca00f1414bc44d03801e04b4681916d037d3dd606f80eb1ded3a8661e8ea09a074ddcb3295f4825b456c00793ef025a401c90d8d031eea160c8fa4f75801e04b48ad81610aee10b421484810ef5340eb3181a726421dec82e8d031ee9456e096800f26ee456cb3281bd2f9a0ac407992138b0617228fad3ef2f96578c964515b825a003cb3181d903aa1decb328f74a26b189c5305069885a593277ec0e301ca434a76fd15b0ef10a060718ede825b003c9bb812d2cca47d41d58efd075244d4c5f828102da59ac83451f5801e) (q (ReplayFast.packedGroup 6 0x141c006842d29c61194ad580ff1e9e49bc0f696dd07420e7425a836d0aba14848ad921b0026456c21694e3243603fc7a795ab090611342ae94e921a206f49a18497045a092c18c8ec526c239cc61d915683db003421694e326ba14ec8c1800d02c2014469c824b0a8214fcacd8dbf085a02bc29d96dd2b560e84a7184410906113425a82b506da157423584650a0e17cc00981ad096658e4348956519c102be006842d2b560e84057859b037105062a096a2815f476c006842d29c61624006842d29c6119423594df2b560e841ce844d01fe12d41b6855d0a0a13bc2b885071e9e59ac46f926f24361d5cade95e3038a59d42cd80d3308a3e146828e410a8205040f686fc801b003437880af33ba10b41ae94df0bae17741c5820d1c86660489a46f186ba003405799dd085a141ca6f8d31000a175c2ec836d0aba2ebc6758e431a161bc420b87571ac653d46a24cebb3ba10b4a6f85030cbe199c290853b1b7a383ca8884b3089a5a3c6ea8e431b32351470b814f270d2ebe00680af33ba10b41ae94df1a62175c2ec836d0aba141c5d58ceb0eae605a5d5c5d70bb2578cc0b40af86ba003428186e30cae1764681400d9cee0e7c057835d0a0e05ac0068431034606940d081d525be3aea5c9c2ef20bd02be1ae85030a0a003421880af0e6647748f740af801a10c473b816b03aa4b7c1cf835d0a0e140c2778505172606a42cd81ab2d1e0aa4057858b20c20e2c7ad95571cb6546c75040af9726166c44c800d086239dc0b581d525be06ac1548a4b2d1e14dc0d4839f06ba141c28184ef0a0a0db42ae844d0b12477430c8ea10cc21bf405791ad0c7a08b4740932f0d722ebc5cc84bf17552e4e00684311cee05ac0ea839f06ba141c277995b00fa093cadc800d086239dc0b581d509de656c03e824f045a4b7c44c839f06ba141c96881a717265b2cb4889dd0b160aa483083871d6e65b4a8dc841265e4b2aa61c4c527f52e4e218816b25be069c15492d10a0e140c0e0855d089a46b4b2f95e113ba292c740932f1732546c5c9532fa65e0a341488eeea83b45349b0915c9d0342fc8698f5d219a432c7ba8e809e2b3e1c78a99d71fb14f5e25c8cb2a74742fc7d98f5d1ca2431a98dc40d28393aae7bb8eb503164012420c8411eb939de73b800d08620d7428185051d5647beace858a9d5739dc1ae84ef1d561ccc2c585052c8919ae32c866b08f539de1ae85030a0a003473b91dd8c6643763458d02a08b1ccc7ad4e778e6639da7bfcdcf29113d6e3a4875d07161bf4ac993d70bed3ade5658aa5040a2a52755c35d0a063aac00681b90a7239da755c00d0a820d742818e77875a530cb8a830505f247bc32c945c9aef4e8c80947ab8766102c1f54491881a4aa20f6c45d08ca593424883c3019e07b401940ad815a071a140c1911d4902c68228f5c815f093c7f340ad8faa1f5c3dc92e3015a5aa4b2c8ed8815b398445f8e6a8153367cbc5400d86ba0db42ae8521050212d421684ef0a0600340e0968f2d96120ca2d859b089a11ac90d85890eae39148ab936122d614fc29e8495092e06fcb678f0c801b0d74140800d1cee162c3a484d90906477407980d700e6140c2778505085a141ca6f8521015a15049688d7701523aacbe49134815b0a0400684d90b36477407981bc80271d5c828400d86ba140c2b884ef0a0a0a04216850729be0db4290844d2436162400984e129a2035c3d58733015e02b40068e6b1fc63ecc7e68d6521a202c46bb8fa2801b10b4a6f800c815f1ccc96886112de61984b5880ae8f570a041b6835d0ae2140c90d858900265934a68846b089a13bc282842d0a0e537c25a855d0a421eac75b85410a760504a248183113200a411382a90d663904b674eb7885a141ca6f8f5b01591eae46f8eb70ead004e226842d0a0e537c25a855d0a42120ca2d87ab0c6e43741e48757015214fc00947ab889a10b428394df092e1eac75b81ad1eb753a4009d0d1001b00340094eb791be3d6caf14e778a064e0c2c5479d83223ada056c0ad1f410f26b1c90508503574c1ae85070ae215bc1e496291ec64c6c140947f2e8639da140c35d0a0e58a40a381030a4222fc3dd87af02520b843dc87bf0ae215bc98d80490072140cb309267031646ec0d182810f3a3dfc7eb43c9aba611341ae85211ec6534c29b965708e6141cb1488bf1de23f5c3dd883507920ecc8ae916b0d764332b2bd4d31ec60d74b30856f0ae2141cb14965726360694b52c18b2375595e2908f632c5222fc3dc87d52cc265cc83951d3aa164d440df50079eea4a9a3cec39f0f393dfeb5e87829e1b1414a249006909322fc1f387be8f5741ccb2684831cb91e46026878f00be20d4424879081533aac0548e9b219a432c3d58ef69d573b2c8b591570f563c72054ce591d5608fc0548eb9029e39847bd8ed10f57282c04087ab017d3ae62a3879323a61e0c3d3883f017e282c78640a98a8e3dfc75c83191e1e053c05456399d963e44c548f1ca99f3ae418c94a91e1d4e1e755823f01ce013472c87830f1e20fc41a879122a9254e75b81911ef51e461d994cf07d50c667bf81911d7102b64a980491d0a3d148289021207a051c45f823f01c64e1a009c14900923d7474d90db219622fc0708191082e1efcb2b8353091e0b8482f82350632422a006c0e702921134a6f800d1d96) (ReplayFast.packedGroup 6 0x2b6c1bd8bf4a1cf46d4873837d25e546d65fa8bcd06ee2c02873cb4f06de31b27cdc14d1f350ef61de95be81f303e48734f9b82b23e6a1f3d6a707560f9c07f83a904a2567c02084270a2d456e0358312a233094c6c48f4b058d0f9e8c183e7036a168424d96a6a1cf5bec9fa94c699db45f47ef852722cd2bce0a58e1291a703a467643e787ce06bc8c143e7a3065a9c57988d30b4206c48f98483075243041d5984d0812402c1f348d3821a023446997429d03186c31f48d38306566487388d30ffa0f441b191f32c192bce8c185a10362120c740844d1e923d045794f49aeae5a9a740d6a71d02168424181b123e645f47ef91670a4e3d22740ce812d4d439eacc9253006542f6b2394552e250f9e826917d1e323f7c8b3815701b6071c29383e70fb5427e3768514a08b2abc546836f14c540d603c8346a0174494804d04d032a3b1a7f3d04d03263e2a306c60d0d653eee5588a6506de2a3a7d3ca57072229527c3c6770cf6298a7c2cae913a629927c1c37118b50dce1b98bd306f230027adc07531853c369b4876a9d7b092c03e4eb9ad6e1f52753c0db29f93a0607c94aa9cef4934c389391068d39b692794e29cb7109c21083c2855b08841564e0f848e3eea6dec55f18c935de1c08afa9ae30ddcb4e4c1b86ee0df453f4a499d4e29247814bb1983631423c8c791155d2dc65d88b71040a2dfa69fc71b24621d02698c883118a3112682c7250e4e30a2597cb4104ee2cba681cc5f04ee312a675c695303a16021e0d1b5030205fc3b2870f232e16840d896b32b3200cc6c883c10a32270c92691ea99031a54c0f4c3b8af21d140c195bf019e270a5d5d25b2465290e62f923318dd0d761ae8c6c83ff0d0c0ff49f58cd21be4703836a934b2edc9728c7a91bf542c05b96fb012212ba0ffc2d703fd21ae8098ec903163e3a3d2ccd918d208146194791b1f22ba21aec35d19bd1d6e6368c6f039a30246b48c688eaf32640538b508de32b74374ca99040a2aa2347cebd1f06062c8044541847e08dc1189052851f3b441478f548a7b30dc19b8bf48a131a2cba244fb8d0a09743ac4445847e08f488043bb88521a3a1aec205186d050620584851d7103060278055095502be92d925d0ea902b62cd84d88027371c521400d801a02b4704836d073a0e84c0b862d015e004c71b40af800a00f42eb85d90a4236cc6f58d99302e389411d815513ea56f426287912d5638fa009c5d922b6157425a842d29be538c283935d0bae17645d595b5002502b6060859b001a02b41d085710ade030405783bb06ba0b0c9a1814087774d7438784ef0ade1d7c1dd86550cb6142429e84a886bb02b400680af01820e841c3935d2ec2141c4d285032706050468785710ade4d0ca2d84a1073a1c3c27784830a4213ecb2281ad0a7a0d743d284450de2131472e44fb8eae578c46f91190f490306060859d018214e429a80ad0e921504387966d0a3a1c3c2b785390e920e2c1c393b926ba13ea2a0c55d018202b42c4800d0e9215bc29a875b0eba140c2a093830dd25d8429c886b074202bc1ce838b21ce2612374c53f31ea3202140c2811ec9030606080ad0e1e15c4277856f015e00341d0838b070e4d749dc97610dd247ac5d7d5a903711ba628e86e907be1d1469f40c1a87203022fbc67514cd1506129915b2e021ccc2fb8fe70df9030600683a10ae215bc0608541175e5d446d14baf874262fa060c0af015a1624283800d07161ba41c3976107421c3c2b884ef0ade0db4cad8da32c8a030429f806f211e604c96549a58a061c3c277856f22b64114b8049978d565f0a4c2cec1208e3e1c87c899720f12536378904e8f4b45ec76090471f0e0644af1479dad521e94524466b8b1641722fac3f7006514fea6193fb097e321a0f6c3211ec902b6056859b250602b4006856f0ae202bc1d081411fd2516c06793550b3613bc22098ed095214fc29e81b903da140c3358f0c888b378cade91428283166cb5c40ad801a0e841ce80af015a5d840a092ef009e15bc2b88da301aa024c2c58e6c828300340569761074202bc29092fd2c2e111429d858b2d460502222c0ad25050cee2b785712cb9050678c916722ea12147a440ad8ade0034057839d074202b4977804f0a42050429d85390a6e06c42b88da31e9e3fa4afa921b0c2e0cec283850d0a1642f219dd4e9088a57c419d4141801a0e741d080ad25de013c22685711b463d3c7f493432bea0354c5f921b0bea024c2a086130f3a141c0a0479d91be578c3abcd7720691bc67c781911d9111168238fd9187a260c805906486bb3ce47d3822d04a6092cb398ef11ca62614af892a8815b15bc1ae85390a7600341d081b52dba02b42858507088a59b2056c00d074202bcb6e8e470a6e14e429d8535089a0e742908f390de202b4be585050a06512472c84810cd63974a0e97c31ffa533c345840d1d724d84b80879d274102b605695c68de3391c9e380ad201625340c889a486bb00341d0835d037917ce33b92a086bb003429f8541089a0e8405781bb2dba2774ad6835d0e9a0d7cb368ffc86bb0034b6e854107420e3438b835d213e5f2a1aec53f089a00341d085210a0e140c72e831926c24552057c00d085a538c9ae8571001a10b4ad580af0b36460a0f6d21b089a06f46b8810d23d60e141c440af801a10b4ad5859b015e))) (q (ReplayFast.packedGroup 6 0xe2c3ae974528b252ac8d785a11c6a1d140b89267056a0b1c35897c30eca331c6378b5109ce09743fb47658aba2cbc34a982131ea23e447a9257234a4e1c3b29775270a10d4a7b84aca013444c521921120124976a4d844ea013484400c99710562290c0c0817f06da4d44acc83a9075640240198d911b86162c2219324a4234d9452182b132e20064908941d20b948465219365003265c4158850724ba5074194c32924214d960b8925c9487290c92e92ef26ca60843c68c6ca4bb49746638cdf26f651b2521c35d0e020de4521545f8d521cd2133d877032e099aa0ed50b0e9a52cc0da89f50dce1bbcb164f718e9a3dc29fdcf6f206206147ff53d7a41a0aba9d0d32d20414e46377950ca70f317c9ab8c4aa6cb05dc92ecc8124b94b9666384e702e24b9466f52fd90fe64e23fbc57d0fee3262972c57d10fe23b4a428b50a5af05c4640525d8d2a331433b9264a35f3e444a65177a5ae404a893c0b120413f9e7f39124a20340c47d88f6f210f141c8925073a96241b27c8c50723053cd68dd9073030e5982447d61903750066007816b0d8e0064b3183a329aa10a42118e5f0aba3cd40d581a51f1a1684963888f270a3e427c6d49b068d3cd6b31816b0d8e00641d194d298d33ad486380e320050066b3180188d1f037479a466385220a4c84340c7a41a031a00cc16b001e1b1c0ea80190cc60304a6a8e5f13be034c92794d28cc700648d7868f18d2494cacc818129aa65c421184290ffa379432d866f0cc64e141b192010dde517c3088f8c98d31a3c0d191af00321574a6a842324ba1d848cb8c689f1b56f48bb8f8d224e440417697e2a4bb27745618ca31966315c658871f0d2a0de494f4c69a4ba336456b8cc1279231a292ed8f50c4e4fec8bb468fa35e00640b583a70d1e494c1b38143012a06fa347d1af0032157492e87612a7a465c283947f0f4a1bc48f998f527ae1a3a92ed1ef225146be1d094d30033598c00c5003a18e3f2478590ed1e6a42827c8c7a50de2378cc7a862725de400a00ccf91034a06ac0d4816b074e4b942cf94d51cbe3edc36384291386556400c9297249d00664e193851b26075400c8f4b24b9006600c91aea5cb003c2d0525d858e0e9a8d7c7a51bc6189c8a14019a52e47bca3f911b222244ac8728fc1222a3ab41d98241029600627c8d6630356003c2d08e350906497491283a1034a06a40b581d525ca46bca6a85031f6e1b1c20490611b264b1c25693850b161aa422695bd1e3a3e44882917b21b63f8c80a914301be00e47d49417067a2182979c78d25354bbe0bb8c6ea5cb003c2d0925d244a0e840d2816b0a063edc36392c72f8a162c1c392810de111f623e90c6a59f3f2c05c5281ac525a94b30525d8a0e48961d0816b0d8e4c8a8f6d13f1fbe43fc86b94172021476e35893f5055d472e39483e5273d3df61238f7d068d46d6cae83a896033f6c824900f227643ec1908b00a33353b4a898f3ea27308cc11e908aa137426c06c8ee0a25f1094b1b92dea23b00141e29198a1eb09c404e50e1849a081a816c55f163d400603c807109c13fe67c090f505da445a7e3d3651fd53d0674285a51d813c8611e955c9d734b3c82741e583ca577a73ac083010e39326e4d50306ce09c43fe442b88564b7a61dc14d02a605647904b019fb647b47614a49864234da51ecacd04ee2ada3b2ccc11cea324a1e0c3c12305113e8da8b0123b50f9e1bc9124878329241e083e71492569c61d91970eca1c3c2278673147a31bc5a88dc915b928f638d982111ea495c51e8cc126ae324a51ec8f7110623e49838627147a1becc4b4dc986ea05dc7fc444fab4e465c3b2870f0ce6113c6378add02ee3ae2227c71b0d2a608447c88f711ea4c1c44b888324ae1e948f986272a5a625c35e84e5089e15ea61dc1b107ce2924ad385a129e23f1cc5194c92e86195432d86f10f4a30ec7a086270df63da47ad993129de0c446e484ac9f8f569c0b891970eca3ae4c1088f524ae30ec272976523e530ee38792810a2a043461d4fbf8e06189c34a9821242a23e419a88972a820e9275cccc718de2fdc64c8cd90e3e139c21c922510f6160273ac4e72ec923c631388f094930f9c5248eb9252e1684241949b1f7e542c0d98fc71cea2b74539839515313efe40c8adb23b6400275cceb92a1639d456e8aa90b4206cc069925d1f8d3ae68f7902d223a055c7fc8f0301b6073c3ea87a32922120c2d04a49836205c41f381af149256642d08483225e44748168fbf1e06442475c815701b60cac19081cf213243843ea82470f46088c14380c2a25f472c580942b22720e045a08b51162244bc57851cb95b62b745668a9923b650ac8978a72a2272b6c56e93eb159929260d791ef223a40b47df8f032212055c06d81cf0faa1f643d1886f2396444c6f182870186292424197432dba5d5c9e9960d2ebe0aba580d1b506fe0e0458051efa3de4a86950838106f22c82950cb4f06ea31b289cccc519be30dc5d4912f872a360275cd11d205a055c8168fbf1e06036c75c81cea00344748168157205a3c0c06d92a09f8f126c2529133200244e47e3912f0a4e514a950cff91e065714816528398c6325a92ec39314e549360ab8fdaa4631e943138f68a3e7312c64c8205182947be56d96af14bd231e34a88c6a3bb1c7c66351db950e0df452f51b5969e) (q (ReplayFast.packedGroup 6 0x40ba367c7590d9d122634b84b91a4227a44c784888d9f1b3c6338cd306f236b4655843b02ee5082367c6cf32163192367c6770d9e497c62a46cf86f202bc1bc8c1f07221c9c0bb86ce98bf081460946cf8cee1a5491c93db11ea1b3c6ba4bf585a21cb46144b4191ea1e1ca9547598eb2317c5a08c7b197e1a5c0bb843b294e48425a0c72d17ea316c3508b410ed5317e9f58c5f18ba31b633b8f3298bf0de4168872d0e0251b4614c8e3251623a4273977a97eb0b445f9c39107692ea627381770c8e4ab23acc759188a2ea46074beb91061c1433a8627301a356a5d4cc25174f4d4c47a8b43a4ae48423accb430eb230425a1d3c911ca30125a0d5fb11e91d661bc8758946f01c47494a1b871a0ea24a2c3952aa924fe1bf837917911d6633b946d1ade238c613918b3035023e047982500322b0c566875915b225141f294a326ba229c55b885b127d251600c8759159a2b645618adb10c719dc34b8701294618844509229114a1e1c45e88dd0ea61afcb8e97a08033023c00c929d10c522069ae83df1e75218e04798250eb200644318c5f19861744349935d16822d2c64448638eb2006443181cd18ae10ec62b896326ba01ba431c0190eb2220434985d102ee139c4318b3926ba2d2c63f4881995e4d7434b8c95169a0dd45a148638876160497c94a28eb34b3404746f1a38e4a2c0bb835586aa5e4a133c4e71d12487200cc7591102006466d862104ce2d3c61b942b1752148ec1388631e09099e31085d1198a139c5fa8a1b186d0066440808f0eb21c0433b8f110de2167c356801927e20e14a15949b0cba19bc138826f24a6099ca8e88eb11d2225c44185230e82164c35e8335056a12d41d281a3095d148e30d86212b7a28dc6e04019811e49e433b87010032113c3a988eb11d222944038883174e25145f98beb0d261884bd1831baf420c6c2914ba7912e229461a8b110c425e8c782821104362dba4a2c2cb066e5c6c17a861b2b7a047c90d858b29b11bc633b8701128a1bc49f8942b04b2099ca8e88eb11d2229444192d7174e5e84bd197b106364a0a4a2d42911d623a4452888325ae2e9c310971a9103023c3ac85d90d4e1cbccb497b717c222046628cb117ea1c7c2738c37128a4ab25cdc68b17352516165887d10f625144418d5b192e4decb8d48818e5e1a9c4404be1a7e236e452248818cee1c04378942911d623a44718883251622046148ca32e5a5c6c4a28cc10c36486c644488189ce15ec956864d17c2465461047e1abea06c40d5935a8eb3023c3ac8c6d186e4a84662871f02ee4b945d488810b3e5edc0698cdb169e1744349862104ba2d2c8c68c97103e1f84ab0488182ee32c46828697087621f444092c52eea2d3a972c87925ce208466d887f27de167c6824759811e4a8433b87010ea623ac47488a511061d6462f8c0909ce547c62b97b7039a5e8cc6897a08eb319dc38085d38ea6238c94581770afe15f432886db0eb113a62e984e911954b5e33b87011986547c657529f90c61af2941cca3291a32ba5d3cc29174e3082889d7a3051a409a5d3d4a318690cc6bbc821106611bc65f5951f17c1099e34c8693174d023e047911315ba1bc41c382668de3023c3785113811e444a327d21b15ad0bde3278580811f0bdc047808505ee4a0ca4d808f25c94a0e0478cdf16a21a145fb93bf1872331c2738cdf17ee1c243969926a32b1cb4a124e8990fe5fca6acc70906fe1d4ca1288e30c9a5df26a0c7091ab1341666299451961324e278940297b31a8c6314b9b87ba1c4cba24b2f81be4654a48408f85ee2e6ca068b2f05ee2e6c5f58b4106f60e1c9b89599232e023c660820d33763a22597cb9b05ee1a541c39371232e2cbc273924b11f223d492b930726722f646498cd78c4e515a5cdc2f719ae34146628b41070251b4471918b1a8250ac5cd4d41a4ee30a2682c2f719ae4b5ca4d4cd79a0a113c66b92f31989335e94f8d05089e0bdc34a92830d2a34149798c3717ea1dac27388f51a82495c66b871307ba46b490d85e90a12564cc9790bd02e25dac658529f9a0a113c94f8e95186e2fd45d48b4f24ee0e5415b84e70cf623d4aaa8d4126f7186c90d8cd6a53f1a543929283889e4a7c94153658d56251633c894494870f944b042f794860bdc637982111ea495c9ae9386a46307c48d6481d89ce193c7594647859a1c1432742f78c8e290c00c9231198e4bbc27382f717ee0e2c8cb8c992eca22049628c3916a20dd4c7942f786e20b34382864f30fa32642c48b5104ba0d6440e88071ab633641ee91ad05ee145a918c205279230a2908c17732894776273987ca35f1884ab15009a9c65b2c1d64e3586f251b23c6c3790f1936b6471946c80871abc0214019801e006251ed35d2ec11d960da849b0371191e38d91dc8897191cc0f4019a012006456e8267070e00643784267a32e28f200cc2672012397c00c8387281a5a0c1d44267a0120ac400c876506da465c1338dad20121d941b68267232e0ac400c85070895099e804876506da465c1588e5f003252ac13395a728b248c2133c2b120121d941b691972956006428382668ecb402415880190eca4d7471a850726b60ac48304e35817241723fbc1671f6d1d9680482b100324d74a5591af03621d94388958f2f951d9672f94f105624d74a5590690e1e1d2428185071002) (ReplayFast.packedGroup 6 0x19dc3a988eb0fe62e8c5f88b4930b624044b38c9103e246b46664b9989ce2e6421d92ad10fa21fc47697f316ca19dc6118b0697332fa45cc8677277e23ac47493070fe6225c38f8beb197230a490d861b1e0a2cfa614cc8730b62cfa4f5cc29189e27ac5af85e315fd313e5ef8b912852238c8c59277183d30a639284e727ce238c5f9946c98471dc436588e6980f30041bd8b5a97eb2f9c1bd8b3c97e70e041bf8677160e497c57e4bd99202259c5e9c1f1235a33925d9d23112012ea605b80b92a16009c038927c974f2fbc1bd8b46972b32a41c08b36969732fc4e98b3e96871aac1574b05ab5247ac03897cc93d70dfc05748638b2a601c43197468227044c02289eb011d1ad633d825d02ee477421c80a70d6928b621c8b4b06ea0bda4f5c5950b0a4d7490b865511be653c2ca81d90b8e075ebe5958f20b9044e022808f0226003c2cb870f0b0a3f3c9ae86ed03ad04b621d8439188d044e0898045025a023a3fac61b0c4e486c63a46538cf60adc12d82828b93225c21d8697189212e469090e918c104b6ca7858526ba4dbc4f581d9025a172432987f518cd194e9ae84e70e3e194c62993e11651194eca781d90ca517264f58a4b0b922e145bd827716ed172621d85c9255a312458f8c6123462f2a2e4c87d10fe1fcc47d982118a62f4cc2d8b28825b171c2e4812d2df606f4ad497ca93d7317462a8277188d044e022808f18b2044a0ebc51503ae171a40ec205161515d6313955e891b05dc40e4113811e011408981d9329e58ec9ae936f06da15d42468ccd16920d6c5f8448da4221c7c246887d1752213c9248b068aeb2fa459f835b1971044e0478045022616140ec994f26ba15d43fac71b0ca74dbc990921726ba1a542c2876b11f2225c329905d2152433ca23465383625d0c2a797cb056a563c36184b5263d15d62e385c90aea04b44474581b0b61fd492441138b0a0764ca7963b26ba4dbc90b836d149619cc089865317461604648465394961c7c246858117322ea45b2458184c205dc21c865305ef1b2c17b448d8e3e321c5d48bdc8227044c89f83931ce22e741ad8aee8227292c631811286b7189c68a4113974e1602022c08f091a31c4022835b091a023c4f5976318a231942ca81d931062c9cc03811313ca53c42738d9f2faa313a4f5c04506b6023c2468c7b170616540ec89eb0d9e31424f5cbd918c90d6e246808f18e20d6a156d0311d5a061c7ff426984d20ab24c4cec7224a065c7c548a7884a3fa244ac62119cd0d6e047848d008a0d6a42dd2dd134921461b8837516091b66acf950d0c831bb428d435b86b61ac4bb180d30b2a0764c41980711be5d44a7887450226246c6cf940925260b0c837815b12990d6e1ad86238b2a076436743b599a6339438f8a1e86b7188c168864104c20e3c0bb835b104221fc1da916119a50ed61da91dd194119061688bb717e62e82311cc2f188a2dcc1c981771b010116047848d18e201121abc7010e7d011636c808f091a01144f58c67011e076433b859509ce0d5c5c280d32ec6620c0de8c53165205c4a7881130872029cbb28d9f10fa629494943578c46023c0ec85950d9e314ca3688eb0fe66164594404583b219dc2ca8045186228b41ab8ba301a65d8cc4181bd19222d2408994f10872029cc9c8d9f10a2216a1abc17706f219dc1308699071e4d9c32087070ca61a9a022c1d90b2a0d5c06997630d62620c0de975102e2044ca7881831b3e502494982b5096a22541bc84e7008a5594325918c912b307458c84e725fa61f21abc895114e0d5a466d6cd0759229e1c784e702ee0de4022918d04ba2bda1abc1d90b2a229c3678356914f0b441bc918f11c62fd494591c70d9a60b21abcb8f04c20d5a44ac1d90b2a139c0bb837928da238c94597650d9e3072431c11303051b66047848d0db219dc2ca81d927d6301c4eb87012a3a561c4758395109e2decbb19883300e312458f94f1022610e40538d9f10b75f5422b4823896a559236cc69516ae19dc1bc89c1090638d4471928b238e4c5c5b69909119e097458746cf899e484a35bc8eb114a17f634986212f4617f410883e11a751a9e666929119210d5e1bc84e702ee01141ab42f78dae1b4436c82f68c470e0459445818e4a46e45c34533840a2f0a295c20516e512f65cc820516d5123604786cf0b2e14ac25e8c6518b61a5c273843b0c462e0ca1f93ef0e3207341f294a31142229c92b885b10d21604246853302e202ec09a81be8c47165c9f781cd24aa303a25ed8ad0b2e4fbc25e8ba1199e188c61744bd897a1a9c35b94a31686228235bcc4102ee484441188948d4f32ec612862382ee60ca25ecb97131212f45d9452b811e1b3c29586a70e02547447588a50c4662b45bd46238b2e4fbc31146a78b2e62b49f78b950b2e4fbcc568677001e0de40ec85cb096a51b447588e3112e4a2c8e386bd0c422e7c6168177071e0d52311c1cd304e301a295c08f0d9e14acc56859727de07344318b790cfe3012295c08f0d9e165c0ec92c324421a44353871906f2003c33b85cb096a1c043a988eb11c6225c94586bd0c4214ac1688c288a574ab461144c191ea495cc4544bd87ca1a7439485d109ce10ec908887d10f62164452923f091a121c26088cd0a5614cc35b84bd0c465bbcc6c97b10f4e099405e41d78b86075c7494759859a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d0ca3f8ba88d4f259c5d346a58c2a21445e846199d9206540cb904f2b2e3e3a30ac37b06e20dfc59345e5a166440c78d868f1fc1166647c88f5221623ea2c0c70912b9148e63d8b3b16b5135e26b8b0689cb334c5f88b49192219dc61180a7098a4bfc47544df980e274c1bf8b0689af2d6c72b8b3489972e4c85f429783520a5a257c6750bc912a62738cea88b7121459741fb83f60e1c0894403864225ea197c0b731b602e217ac02917350b9604781fb059f651c0894297834e12ba0fdc08f08a231c406541758c42148a065c08f022611440ba859503b25d441c2925327e209c413780330cde19a433282d5285664cc065873517c1032eba883f90c32185425984a90dda032cb6683c329960e941a292ae83e307c49ac417588a2044c047817505ea07642ca82cf01a648b410d976331060a5c16181fb111e0ad410891d5044e05c42e58079006212d48f299610b3210d4b8b85f119c24cc434a8b330d8222f445d922924ae17fcac48cce859f0bd42ca82cf17862d8c1ca9140859f1c6c1678ba116e6139c165981b0e0a38f49d942cf8e361c14167837b056e0b946178327072a0cba172c2b709ce606c71e912921b223e447b839d0fe6232c1729102865f4434863839d21d90c9e19b8c2e859f1a8c5a38b1709ce492c1ca8e01059d0bd660081d90b2a311419b82f51a0e48b4bb186b1052e07ecc038ca111be2d6c44a85cb3062029cb8b8ea285eb2edc6008c45066e334c38f84e7180e2d6c15b82f51bf637a41ce8dd285cb0b9448042f584b619ec34c82cb0e0a284c3f587f111b22d2a167ca1311ed0a66018840282eb023c089845102ea1c6c19387012a3a23a4471918b24720a645df983b24ee2fb414b8b5e85331c0404781132a3a238c8c588eb112e2294474869503b216541bf829905ea48b40fd82b51046172a14cc37f0e0254744748883100e23ac44b884f0cee023c089859503b20a5c14c897f16da2604165972d2e360cdc4628b9d0c3618bc31690af05e6048c0f886cf059d0c9e9f5817483f707642ca988320b2601a0bac45102260d2404781750e022fc4618867728520cdc1bf8721059623a4857880d1106048c090971b118a18b42b595e510e60cbc14c882d073505d604784510b2a0c9c380871f03f654740ba86b717fd0c9e38484e708a2023c33b81fb0e3e05d4bb1988302e235647a68c1c83f71144089808f052e07ea17ac69526d21db417a8b6d30762e7a17ad277185a19dc88941758226120c0ba8b6517fe19fc5e24175a85223ac4528175174630c4c138cd082eb50a4474870909ce05d45da930316e905d61a48174859f1e54b7c8b89078a116a14cc67712ce1c043a988e3231623ac3f9829924ee2fc45a4972330b61a9a14cc67712ce1c043a988eb0fe62efc587972330b630ac9488c12852f16540ec97511a0e034c10d97470442060448d83f91c9507ee33b84510906044c1a487010e3e139c919875102ea2d94c938b7482eb1c0433b875111d2220c475889724661c7c0ba87411e0a2c1c19b8b1882eb1a6438086770ea223a440388eb112e1fec3f988e32466139c38f862f0c5a189c0ba838104b60adc329890130b21b0c05084cb10be21743ef87a3104e59bc14c829707320c7c19381fd1ab2062c17a4175900e139c38f8701160e25a44b28b1906fe0b2c19b8d5905a613a416782f302ea07ea228c451011e62b4047811308a2135c2cb943a89af165c76f922103021b7c37684df0b2e3b7c0c081d9242607642cb84d72da25f3444793e302be0eb226fc59703b22c1426f9059317e5f34c3883ac89bf172cb68851b146e223a228c11309be1604228942b19a632fc60084e7180e2d6c9f08ca10e3e1c1462282cb066e4ab443d880712be2f4c179445182261604a1584df0d4a32a45f7808f168e114438d8705304223e447b88f5260e220c92b8cd7243a332c2728c7e88a32d1c647924908a2212a352c4df02262394352869511fa2cf45f3992f184a2e6ca948cb68d4b1a546318c848b03137c089808f0b021dc465f8cd308764ab443e884f176e1a9452782d503b24fc41c294370756096432e866f04e209bc861925316b6528416397ef0066492407f8ce5289a32823b8d2c10ee232a44738ba08ee34b0447e949a8b03137c3b8858097672e6c0b8992e8b0332fc5db8cd318024ab443e87f3180e2d6c2c08b4b97b232823b8c4df0ee232a45d092c111cf2d1c33d86d1072a30ba368c25b08761b4436986d723225fda368c43b243a5f4443e86d111cd224ec20857e8ee3137c960996509be4b045f38b97167a2fd439284e7303649649f388f70872224c3f68beb190a2ecc65b44df8226137ca15808f0ee22d2c6278bf1169246ac471928b11d2220c475884f260e1c249248cd71922333490e84e50da631fe2c193dc989f4ab443f88ed2fe630a6a428b06984746acc928b34969707646558b4b0e3e2fa459f91ab11d21a142738c2705960cdc5098d59285a365a3b8c77111ca02bc4b3c37f07022bfa3b8d3eb17be2cdc8d588e3231615f69238c1e89bf044c4b384df293605c42be8cab17462d2421d94050ee115f6273857d173321fc476952a972b521457b477188761a143b88c230d9a21f490e44dfa93605c49f5871b172a137cad94b9597222cdc5ca980293d71b2c911496793d62e645f8837f0e12) (q (ReplayFast.packedGroup 6 0x5cc38281fb03861c7c2738c5d05c60dc432341fb8e0a070c04241d782e607ecb1d808e82e7030c228826702e6075c5ef8bef05ca2fb41bfc7010c425474921950685cb1c042d6951d07c223acbde889705c9075e0b980c308a2075c1da8be683af030c22883b5018605cc0eb82668557481469188d70c86553a0ebc4510556075c5f242ab8e3e1c042af867709ce547469188e90c3648fc9f241738186099c0b9844b08a20dfc9668ccf0e3a1a7421d8a25097e18844b083e3055631941b881771646622c3f38855110e228445d848b0b4e16acbd1863f0ad2071440242ab897e18843828c2f064e5c6cbb4974b11ba2e8410888970d5e09ac15582b50c7d0dfe0618173089611441bf87090d2e19dca1484bf170255445fe88e321be1b6c94595b30e7a50b2225c45119520dfca3688ed0f12238c94588e9110623ac4278b0318fa307cb96971b2a7e32920b9c0c3089605ca272c5a30b161364b5344d7897e46f2246d53f2409112e22883b5897e1fba0b9c267018605cc22884e70e3e1c142af92cd184a32ec16588c50ba252520b9c0c302e50ba630d83e12f7a07320b9c4512852238c94588e9110648fc38484e725563acc326843d02e61c7c2af83570e861e647ee862d067e5452133c26701860ba45ef8bf132ce2fba174c26705d2030c5f388e518010ba613380c305d22eac061826705d22c1c26f86851add0ba65f48e9507022bf2133c0c304ce0ba42288ca9076a334c654996f11f2225c2f78ccb097e168c22688fb0f1223d492b8705144a28a49fb85ab0ace15a40e2921b07ba168430d9155243a13ac90a833d27790ed6669996f11f2213c64792b3168d0ba6061826708a250a4471918b05d265bc2be42e9995650a4474888305d2186cb8d8c3085d30ba4648942911d2201c1bf921b199a30c43b78b4885d350a4476878911d6213c1bf868323523502173c38d074d099e06182e704ce2394228855f0e0a606cc7a88f7196e220c902861b243631dc64242e784ce030c2288cbf0abe1c149568d3110f5099e3849233018611441338709285223a4441855f118a309a172c61b2a0d0b8eae48c5c85930dc4246420f89ce510a061d8250185075e2af8fdc82471c1446240c38186048c0eb42018e36206a091c2e502462fc457f982111ea16645eb992b17960dd4591412382460804107992b0e36206c34a867b304223e4983889719ae0b24630420fb04223d48cb836d070e2c8c58f420182460b94100820f0e36206c3fd420f84024dc44118c8b11e26082100c8231659048e5a4808510a2319c166825d02ee0d6440f8821260e225cb948cd7024632420ebc0c303ae08044f68bee8403030c0eb820f04021c6c382881b12ba3192142c6850ba5080617280c303ae0a14220820f0402608447c9307112e335c665868b2436345c30d8f0517410a162d186a70b161adc763820f014e535c647420f968e080638d858083af0b946698bf1285223ac44b93071692139466b8123999a2d2490d8b9b235a186c1008f05217a2e8a061c0c302460b9439281d68247083c17280c302460b8cc95872509ce4f9c442855f0b521fb434a98f519022d5c92c818715f62f3c328864324620a12171c2e501861c94091820f09ce4f9c442855f0b4e168c17186950fd50b8e2af937131ea31dc5ed42c98b121b02107c2e501861c1424181c38e4a157c27393e711aa1cfc44285a708361d0c31081c282470b9406187250246075e2af84e727ce22142d481891901048e0eb80c302464fac2998bd082470b9406181d70abe168c09193eb31ea32045d98bfa83af030c17287250abe1c140eb84e727ce221446a85a90e860624171844a83af030c38282e50abe1c942d184830246139c9f593e7110a23542d3873f0e86186c20d921b19c217e40e1c72509ce4f9c44285a903861a54c0d8c8124b25f4c47b8173087a48fca8a41238b161adc892917d20d248940eb412186f235da061c4d726ba030a084c4b51ed9030e17280c3180230a44d589a7160e1c0447488ed0e3e157c2738685247e220c3c494431a46526495187430b52104418e814b04821c2a061c2e509ae030c26f85230e1219dc2e987f481870b9426b844d018600dc38f855f0e0a139c3ef80a1024248fc44194990a5a14bc90287430822052c30d833d118a486c95389f70f7e0ed409b94290212510a090c87b11121db2061c34905ca137c26b85a30e3e157c38284e70fbe030c72f82b102424d44c9794b317360b24a2194830f0a3392090c4df1d8e342475a85071cc20484091862905d20b9c7468ea5041e081c952921a8c53139c382871f1192194c43288d7050e4a8c462897a81871c141a48441089a120c761917d1c5e44eca85847508e611b478b8d1722a245c406f84130ca60b2c1cc8829105620dc3d483cf0c52030a329d4431196520c3f88653176d1f7e5ad86771a46186c313921b14c1135e17284d70fbe241c5ee47df810a1c14428871f0fbe1236166848c89af0b942d184df0d6e157c2c58ec709ae029c650946d11c623b494587890edb1db47594851b17a28ba40dc37b1035212e26280a722e25bec761452b8a562e0a323c1770c8d1fd663d86770fea348a411c59930411fee38d8c490b324a6a3f5cb57178d1f7e4838c528ee342ec82d82ef1eb11db60c385a88d83486cab48f6c8d6f) (ReplayFast.packedGroup 6 0xeb40e98133021e009c011802d31c256a40ea81d912be2e9c3a6925313ea519c1b5865d0cde100c4d381bf0e66035459d8b930a461a3c8048b1d0ca64c8a347d77708fe1ffc28585528a4756a4283850f0b16154c3ff897888070eb40e98133174e494cc70810f06d6519c01189f501861d341a4895f03b2040401695a90b3606ac0068403175213644b0868e88071974ad485210a22143c291858b12f25d143999685172618cc2048c6911e24cbc32391811fc64414af28569080523c686a88f115f92ea6337865d29e611fc1eb9684974f257c06183ad03a604cc08095a90a420e340908ead218a3f0487280e3009208f40a591250272141c28787bf223e58848884961a78a4c8a4afc3ad03a604cc01396768f9b076444c81c10b360e9c1b6819f0f9a1f4c8c588ef12c2257ca36908d097e491c65f4ba38b4a60448074b93845208ac03b937892ff1d242868507337e25fa5b9d35d09b12daeb1488bf1ec52d963168f1c830b351c6be81851b3528be5178d9a946f030c29c85071c6e28da5b1c4ef0ade3a4436f94d928e20f5c2c54b5f9eee3ad40cb910c897b12f45bc4b4fa28641c4709912c96974cbc863908b05263bda59ec9670ade2d4a0a0d3371c9205049ca4a3fa1fe45f439e9184947728ec50480af147d1a9689f8fdf21c643fa0a0d3371da6050459e86a50f7d05067e88fcd1db205047ec46a5a54e159c3529170967b438c09e8e732141141628297ca967704cc2b780270aa60fcc06a4b3782420ab2597d0cd1dee432c8498ff2963f4cbc4204b1da27e42c487f90d71d8e41f418f828d04f62baa583ceab1d8a132c225828d063e2dac5b980af16e92c165308b1116a22d3c6b48b4c95fb3ecc77b965b21160a4c4bd4afb91aa31a2265d3a309963d72378cde30de1216e3e9889111de1f348c585ab10b63dd48014a379c7259b4854468f9fbe42c487f90d70d1e3c62518cf97030e39aa378c95f11c6462c378946318dd28be6be81871a1928a62078415228d289680781871d850cbe9ae832e940f09045fc462989de18a24fcced5030526ae7da8321063e3e924d3d66d251d26963059986932f08ec709498189de14724bfc5392c3925a68488fab1f71259e2b8816e8a5714ac5db489586ca1bbc1b38271252e562c0df889501a92596ad485072b2e4eac2a9496191de22442d5895fa8da0d7246acde311aa16aa49fc71d188523f6281994c90b751b442d48d5910a23548c5870110b5232e0a888ca91e305640a68fae91cf0594c9a48df8e9a5f1a3fad4ed0fe9235644388850f0e462c3aa885ba5b6216c4d292771705232e0a58f228a6724fc7c18532918b519c13582a916864ed208ec4f705ba047244ad59924a600cc6d395768beb03042fa84aa90cb11e4baf950b1fe91b9636f86e50aa91f9e07981ad10c908063f38337162230e41008c0891131064206915e90e70c8451a48658ffe154a42fc0f30ffd1fd6a899199029a3c7a3f8c7f50fe245bc20b91488d4b5a8443a8419228917269cd82c680131fec0e787d50fb21ee400488650836106473e885f21c61722004c86f0ff6394c3c9856b009200242e486a51f892196757886521c622fc7af486590be10747e9485f9cd20644793485da25e182c4b648519b9e08aa415c82b2082105481c482b8832104c81d47f588321fd23fdcd3d28961fea352c6a5236e3c940c88e668d4b3cfc80b8ebf1f3d185643795a482431a9430a81209053055c7cd4821806200b420080790265206e3998f7e86e30dc4847480589023cc2284c509211d0dee1bd8b308fff125c297437b86ea0dec3ff42a581aa09cc15247fba04a05440aa8f3e8feb104c20d914e8fe3105420e914a8fdb17644cb47eb8832104c88747df89b2423ca7887e70fbe30f4ccb920d30311f7e5dd85990fbd1f9e5fb8bc1040a2f323efcbc532de2ef23ccc0f323c11e5629f806f0a121dac16688f524ae4694a17476dab420aa2385d6091b090dc629f806f0e360dc44fc92ca8db7019403183468d831214424450986e20dec28446a782ee2ca458e80af164d142659084bf1639079e83381e70a111a769038bbc8ca7093c1034651848e4832326c5a528a5191e31086271759190e84c910905263c0a314d5a90a0e15522e4d0251ec2064474f458188321e522bed59929e114ce49f8be68a5f1084270418b9ff63dac0c58ea88a4714441f1446181ee3f2a228c51908c2146a225cf651fee062c75242e385c63ffa1f1c163272d0b06aab824f0d160b02171c12b1edd0b2621096ca84cf168489441d7898a35ca0e1c4bf146216aa061c0c303ad05ce2d09178818705cc9ae81730186070c16492cd253a099c2d184d91c460b8c63e8c55194e4d1459b42e38186070c13385a309b245e4172832f05c63b0488d8195031e411c0d2900c85cb0b9487b947f32d90b960d29743203d0b8e2d180c309b205cc0e1826722ea1d741b691791c4a4a743a4832f1d820b8c80681870b56222c4438b230b910b8e0d2810d23d6479c1d698190d5e4f8a164c2670b4616842d1956c84cf12fc2628c7c8387075c1da81c283f7003c8b841c383ae05cc061935d0386241c5ea41c382e6070c9ae92cd253a030c38f870505921c140e68c470ba2281c1658c04838705cc0eb80c303862fa42af81fb27922f220fdd37131ea2f8a0e1c0c303ae))) (q (ReplayFast.packedGroup 6 0x2084200920928321fc4ade856b2301002699e81b88007030c2cd859100064d7426c810f00125d841c383a1113201a417283290a7e423c38d86950f2901a6061859b0b22000c9ae84d9021e0024bb0870f09de0e1c1d08749113256a44bf806902e206c48f58745021a53c4723807900ee018c9f1803305be4734143905704da478c37e8dcd0e32089c8e282b3246e195434883df0fbe1e5483c91711e263f648a6917b22ba08ecb7a40698186000c4bf95a90b3616449ae84d9021e0024bb083870742226429081b520ba2c04687850f00d207cc10091f31d4a43e4053927483e73d040c38fc680d340a47d08feb206e20ac823903d1d0a4074083803d01ca08cc439401183123cda004c10f00064d74bb095590cba030c2cd859109b20ea40d2836700120b8c28482e48013043c001935d0e1e556432e83a9034a0d9c0e986570186166c2c884d92a7a1d843a4889912fe143c1f195970ca6152401186330866368c1b897eb06f644da001c003034a043c1d081d50186166c2c888990022002494b91f5058e0b8ca68925d17e665b425f8bf4801300440618003034a043c1d081c10b36164444c806900120b8a034c0c30b22043c00183a1034a004444c85230b1606a40d5859b0a421ec4239812126aa43947838fc11ffe443488d8e97222200a446580df020e0c843538413239a1a7451a81f320d9004606184ef000606a40d581a5021e0e840ea81d30b361644290930f026600b4080801100d25a3cad595af23c2534496c8409040e37347148227024243947838fc1221a3ab450380d910e501a606180110006074c0998101005a043c1d081a5261e06a40d585210242473489290e51e0e3f048868ead223641b428780d902960c8401b8239146a141c3f540118006074c099802726aa043a004d0e706e6070c29940038186166c2c8810f14361d341d480030a7215bc2b895ab0012563c819835f2f963ff42c540098186166cb3a9845146e368c3f0400394360ea41b6874d018613bc2cd8591021e0ad444c85210dca1e640d781b102fe0d7c1b083c91c8e000c51d8e0700d200444b387ff256a214479c939521a2073c00487d51e7a3d1a008c1b1035e043c8f58079028a00449f140698b1601a4599917d21fe1d5c39d8737325214f2008c0c30b22391c1d4810f002211e41ee9701147d0046226854709de144428791e30902373415991c50022486c41495bd23023f8c78e8d3522d50f262cd859101fe56ac8f0900102662d8a001c0c30b3613942268a1b0f3206c40d7810f09de1b941d48521266e000c4b38f39245e407c3ff92b51d3212fc26483c910a3094c7ad86331b1237321e4ce470a8e0f2412092a70f7e21447d088bf1e89214687190d08fff0f74389851a80074cdc88e96a70362391c226854706c20d7c0d7874d09de14848f585110a1e01e4031814527c6581c8f1848105661ccc00891c51c521fc43ff8829097e39742d291811fb63c5c317800310e520a683c914d132e45ea3ffd071169e08ec8a14799821e030c27786e50e9a166c2c88521308a4d6c82e992f13ea56a4288850f0b162e6c58081b5089a20a4687809506d61bbc16e8557272e1e6403c93e32e020334c39803307621ffcad895bd22ad1ffe7e38f41030e4e52372d03301ee5d84a8594470ebd10ae287810d013611ea12bc5530ffe06fa087c3ad03b2030c1d3800d075a095c0ea810f01860e9c9a6875d085641840e986e5034221aa372d35d09de3cec387855305ce554c936886b03463aea215c3a7075a10ac06181d9001910ae12b935d075a0764061859b09b206ac0d283a703aa41842778387021e074c44c8f3b08060aa421592808807030c2cd84d906e20b92173c4ef0aa615e479d425790a20eb40ec80c3074e003406183ad03b2100c17384ef030259dc2c581a30a8e068412b810f03aa074c29086e50aa6155428d873307ba1194aa988fd0c6608b42418f632c522dacb30814700721efcafc87a9254e59bc5b244038806214612b918288070b9c06183ad03b2095c2c584ef074e043c0ea840310d51d7ea5986e72afd148e7c59011031a449212bc3ad034a0b9c06183a7035206ac2cd810f03b2148ca33922b118a0aa437386ef2416534470f86ab09de162c12b880531da622212bc4ef04ad148e1d681a5021e148c48f8523075a0694173992f0352043ca3f8b9b041a387a291c3ad03b2030c44c81a50352043c173811d325e0e9c1b681ab0b36162c5cd820d0a462104225823d160e014c6ce90f510a21ff2291c10f01860eb40ec858b034a0b9c27783a703aa100ea5986e704af0034abf410f8a46030c1d684030e1e074c099810f233e0754c7095a903b20e9c0df825701a6460c5b987490e1e194cad4850712ca154c152c42529a5095ec7095a9037e1d2438786530266009c0168b9316764b8415293b9041a18cc12b42a58e9256a43ae86290a0e1bac15285528a47030c1d684030e921c3c32981d30266043c01381d526ba02d401695a903b2166c4bf81ab16e6148c154854f20ae4754cd096c70ebe478c28788f090e7052c43948f1acc223c48b890f90e7a45ea478cfd72b06114c7b3468f965e434a329c5d90e660f8a291c403075a0764061859b16e606ac4bf81d30266043c387919f26ba00b4ad4889906e245c475090f90e7a4f148bd44038186) (q (ReplayFast.packedGroup 6 0x3d1230cc07900f60d1a29cc3c5000a14e4158460988da13622facbb11941178630486328a7314e4a604535883610648b145338e1e4ee49e5450d9056411c7e18e851f42052c4c34403801a003a200cecb20a2061c80a42ad88020ab21afc6df0c810b8e6c887fe823b143cbe2410f8e624bdc6aa40c3893203e2001c0c300060474087839f06be0b8c929939d13110b8e001811d0242043c1cf9124821f0b8c061c003023a05a41a3824d048e09541af807b0db60e7c3b083a303b2043c061852126ba1c3caac865d2a625b2c2019253233e0d9c9ce86ef20860684939889b29120fdc1dc8a6126324cbc57895911e29100e08e81d9000605a41a3807b2d96091c1d19531049a09541af839f0186226444d8b3108f90b8e001811d02d20d1c03d86db03b20e7c06182e324a656642c584032d0a2934282cda1030200ca201c0c3023a07640018169068e0b8c087858b06be0e7cacc8b9b24a61b6c1d18505034249cc0c085f5103623f420145059b420f444ac44038006093412a811d07460e7c087889b0c324444530906d0bc244aa171c003023a05a41a3824d048e09541af807b07460e7c0618899021e048444d910d16625f64c3982a912ca068c171435f86be043c8c1435f823a0d7c9ae947e86bf04740ec800302d20d1c12a83a3021e162c23694d282a7141c4a6411d8006043c08e815323ce25320a9c11d26b6043c5d7411daa16000c9e881bb021f100c08781530186069400191e70db613bc08e85392d0609441d585052c0d04760878003080606948f397cb0806043c00180c323ce06bc0a9850d023a0e7427786db30e216441af86df1d2247840618003021e479c0a98403035e143408e839d09de16442c587ff034a1554933435f8b22162c0d2835f09de381c3a6944923c6146c3998b6308ca4e9c933450d89de4dc4387935d1e76467c2bc86ef0aad100e08793d100050dee11a873882a7030c0a9856f021e06c40d2800323ce16442ce86db30e25a0c6e1919d07560e349ae840286e353c415485332b41054e08e838d0e92000c1ce80c3021e53c40d891e70b221674277805d26ba1c3c7b987332b420aa4201411d8006043c0d293d123ce0542087c10f0186000c0a9837b0db604741c389da823b14ec29a853913ea0dc408e85910b361674853850d073e4d6a286cdc90b16148a1b8c50d1ee1054e061800302a606a41cf837106f6540c1b286db1c161b9c37786fb2836155a1bdc3710006054c061839f074606ac0b4810f0b3a0d1c12382a905c60dec755437182a6000c1cf8169021e4c3c001939d005a43840618591073e0e8c0d581690b3616741a3824705521b949ae8e7711360dc459891368dcb0484886889b1661054e087935b0186166c00195a9273a009c0a98d0730e245920a9c0c3000605940a986e5073a043c2cd859116e6239c79a46e5868e09441d54153821e0e3459b410f82a6000c087839f0677465ca3f4153818616442cd859d02a6429c08780f500060e7c8fa86e50242148c07a839f2cee0084a3f81692a1611d42b7833b1b1a09548ce96f30d6637f46ff964e82a7043ca3f935d0006043cb3b802921c203d41cf91f5074651fc03f86e50242148c226950b337a11cc783910d1ede431488f906d2236444414880df017a054c20c82372dbe1e9a087c003021e4d74c3880b8821f1b94a8580c30006043cc3880b9036a59d42a2875e821f1b941c6810e8dcb000c0b28cf7068d1a9e08d978c8d3b406482882371c2512f6893932f0a5612f4380875511c64a2cad9465381ba30fa2aac255206a18f229ec721127d14ce39987ec8a1308e4120908089cb254c81e44c9807200f47bd449786564252200c40130d63faa200c189032a39e21efd0291fee061c75243c981d25a82194c3292dba0a06140902886e729248d98e4e86534cac81442e7ada60542172c9ab1f6a3ef4191909684af3ec40c68fea82a301a4400410f82424fea034d04b1d0a065c7a240038006043c061806903b215b42e3858302a25d844a64201a1363a120a8c06903b2000c061856d0b8e160c08785cb2b52154c2109705092e06f2034c10f00d20e8406180030a4208040a881a103465b745af82e504ae05fc30c42578742030c44c812104ae0dec745955885cb43947838fc11d5a3dbc06c8081064222fc3e087bf102e1ea44c9964920da591c84e41518402043c03483a103aa000c0a891f510d50546034810f0006080417281a72b160e840e980c3113205441718eab02420dec9ae870f2ab2368ca38946532da5184284415180d2043c001820105ca069c1d0976126aa4d740148121239a43947838fff262241b47b78523020a08e40a881290f6211cc3d9911b19ea4442172d58b0742075406181bf2a160b8c755889504af030c0e983a1113204841bd935d0e1e1d84a9e8da328e2140c1734201821e01a41d081d503a6030c00188992b52638498781bf04021d249ae870f0ec254f432986330a0e095c17280d306510d8688d8ec1031e4032194d1290a1245e2172d7eb06f64502100d5a90006043c0618121224a141c2a988a72fd501a60618003021e01a4100903312990b7e1298f5b0c7a36245b14201a6b666c40dd406989de1484ad49921037a06e49aa958f23d6154c2aa87e700f201dc0a287331d7247149ca8983039e1f6443793e3300e) (ReplayFast.packedGroup 6 0x13fc28386fd0262143c8d687731c5218ccc0c846b1c8e4cdc21987f10e72368c40982e32c6a07943f040a1a59a2454b5380ff0fbe534411394be813702440018385012a1674a788745035e011417c859f03620c34183838b05c2162c00c92cd09b2101c72396a71b26142c0b38e5f0aee38a43638227081206144b4913e812b0244001838503620c341808307008a0e2c1b680a120660eb404a86591c72141c21589fb1bda38cc39e8e44812b0eb4819844d035e04340018717038a13fc283809b0dfa04c428794f1030638a4010854703f2391c2158481050214848f18dcd012a1f842198da31bc6204c99b873902810a0672385471c52000c17080190b424cdc4e187390e6a183c30382e30fc21fc414041f9875a0ad422684b508d603fc8f089fb0ce21f8434884990b4253446e6920d03f209ce6f08321092d07e6ab28c4518824b4c60741c5875a40cc0868003227e060c01081c508f2142cb538de305860b142808de6838b0434001871710561f7cc0c868b2e0628fa050c1af0122000c0d8830d060e0e2c17097430b1644fc76390ff1fbe413478c907d03f202840a483212c5e20443dc96b70d4a120c29085a0830b43fc2849635029605547d0409584a625b4cd094be81230114001838507160714a8581850e96167417c81b505be09cc1ce93550052024485495050d5e4f8c100809485bf162c05c96fb05bd0be62ce874b00061c5cba193512eae1a9c3b9950505bd06160e2950b00061c5c17082f9337a09cc1ce96dd2ec24d540da847508e60bfc00c85470652061487b83051746412477080df0c821cf411990512db64072182ce5f25a23a1c7a585a084e7071417c950b00060e2c38b8305030a162c23982ff075a542c0da815f0286009c05982b104e50c160e28003070a0e2c046858b26a2060c2399497001a0ac217fd67526510be60e2950b00061c5c8548e39035e4d44bab903301ae0be416f852123c647f48ba91671e323e2c7ef88890d810b7e3f38018838b000c1c2838b2f96071416f8305073a0d0c1a2935b259a162c8d6859d0b3e06c40d7874529e218dc20382270c66364c8938b2b0a820bfc35d901e85ff113423299c10fea139434e89f706310b7e001838b2f9607140228385075a4d6c966859d0032167c0d881af29e20b7c35782c317710b7e9668745080e364c79c800329e2162c170881327c6493cad58577238a391c99b921b2bbe394c171922f130a14d4140d63503cb0c846f041c5af960114001838507160db49ad858b036253c40e28305073a0d0c1a291ad03ca0abc32882a883cb449c9ad94f102e2088c99784bd16e207943138b2a83cb18cc7ad863d1b1210bc97441c580060e2c9ad81af2f96162c1c28717075a07944b384ef038a0b0c1628b3d16a60f5c28d41c580060e2c9ad81af2f9607944b3858b075a3ce4140838529e21f640d88547245e0b846f18813038a0dc417f8e53235a392476282df063e2cac316963486e313bc38b809523fa11420f2c0032f960e2c9ad858b035e0eb479c8281089a0e14a7887450fb206c42a3922f008a0b8400c85a10882079435882b30ce211ac238868b1386407c7238e5909ca577c8c4841316561424b1a8e1306423e8a0f2cf3905021f642a3922f0e2e0b849f1924f0aee204c0e280950df60bfc28d87ff1ca63924762847108ca418cb80831f1de258d204ac3152afa577c27e82c6808b000c1c287170cda0254a8580450602079427f83710dfa04740da41e5800601141808307012a4fd403886650cda1974bd780f92a1619bc23b8513206606d4085854d0285011604a93f50cca19b432e97af2a16000c1c58717008a11cc0f281b510424ca4139c0710e2e1b62100c7172721079600183850e2e5e34a5d949723fa0ac2022d0a90cba1994336809501f219bcbd7847727ea000c1c2838b0e2e40cc17c85392d4e501c02240958cda000c1c2838b0e2e20a4139839d03ca4d6c18084ff0dfa025408ec54d2b3d025632e81b5012a162c3b2811c838b071410042e3848208cc11c905283cb0ad4332866d0cba000c38b858b2d9e1ec4a78818306e20c5401181e507ba0b8c90d89790aba47f430d84b50032169c362888a84e7000c40d827286e31994336865d1e0109ce001838b070a20a49ad86650cda197400187170b165b3c0d897c30f6253c43b68273055221cc2d0873306e2475418a4873875a0d14ad0860f25d213342688d8c90df2894824476d8cca19b432e87172d9e06c4b2194f10e5e09cc3b683ac90a31534a2e482990524172415d1fd338520a600197cb0cca19b432e83851e0120869fa807100c201d4332865d0cda593c33780030e2e15dca978fb72cfa47f2320d0f70c822e8c7a2882b27fa412240dc30707591ce60aa87388fdb248c8f447eb9b2214623f3c2b12d4d1f8675a913b206e43b48389143225a03840ab85091c251f7e07f8499147213620fcc1f921fd1f666a38d0d0322366a3d8c6f5023260620fcd07d1fbe413489f814903f11e6689c91528f2b447c7c4818d201d1d7e6858d99030e35ea39bc73706420c7c7318f93030e3e6239bc73706463a3c80d81871fdd1d5e28893968e772db42af8b6e8e73052c0ac8f9e8e6f3e7473281871f291b9607d82c68db703f48f046419f8e403a299d0a11ce63f2212bd35d0a6500469fd82570022)))) (q (q (ReplayFast.packedGroup 6 0xc1402e95b7332657ac18ccd991bfa06246bd4305830a0e742eb85d90c66573a140c5d90bb606a40d582812cfe51042d042ffa23a162a009c005078a175c2ec999500250be6aef831685c700142eb8dfd1c86342c9358db283e700141e285d703e50b7e2d78e3e85b300141e286670cae11ec55b91ef19f10af600283c50cae17741269444845708acb0f8d8e850b001420984151c310a0637586f7263909ee2939092845705640ab8d8283ff58243858cf1031e359a0fcc5a30b22044a0f2c6b11cdd0506033806109c5016607b8461017101160a081a902820114002865f0cd2175c2ec85dd0006016431981e5060e0c340fc81ab07420abca3f907b04561134afb8d63302e37ac5798db283f301140a0800303ca0c342eb85d90c6600141e283a103e76654cc08a6083cb01142eb85d90c66050437c800305c20e7c18a8e0923ee36dc6b18deb1a8a394470141c580ce01948d34141808a1be42eb85d9000618cc0a0839d1c120c5471b819f8a0e573a0a0c141008a061471b99bd035e1d7a0a0c0450bae17643198003000a00f4170805902820e7470499972612358c6cc98171bd6380c0248149082e39fa0a0c045028206162eb85d90c6667720a0c0450bae1764001838b0bba0db40a094d119fe082411386eb0cbe1ddc2eb85d90c6600141e28ce3302e66546e38ce1015e32d20a0c0450926126c2418059000a00f46b18d99302e375470b8d291c6e052411f94cd337a1e9cb378d0a808b000c170804501360e841cf81a51afa38146eb8ded282e06a46b2409b808a06ac0a0859d000601141cf81410a420e841c2838b03820db438b82e1034a06a42cd81d303aa47b42c5844d001a06140cf811f06020c34287812f0f9a478cac2945d235a027c319809b055231a457d8b31096a2cbc15b86471ecd026e38c800305c247b42c591ad038a2014aed84b50d22026c2d5888b110e221444b878723161dac990946d2eaa1af20e2c58b0de207ccc5781c4833f13bc2c58717265255fc3ff83d708ca112c4209281047a18cca5792df160e0aa402987170e662d0c110826d1b4e373437e82d91b9d050602281ab008a0504966839f0742000c1c2838b03820db417081a5035200642cf8403033e0c340f286af1fca01ec20291ed0a1e04bcaed41e580060b840f292cd0a8e06148f6858b0a1e46b4319907b03e63a847ba90031ec63f5c8dd814d020e5a843df81371492125a0f9c633089a38447b38ce10cee2ff439e8ff71dfe43c49ef909321e5079625a81850b56221c3c3855f28da2c8c632419f80324b34170819f03ca07cc11581ff045107ce3cc8ea127464cbc25f86b90d762e5c6918b9083cb473c7f282a90dde57420cfd2cd05c253447f28cef23da66f40c2844b1d562c7c0f2873a83370cac9a54141808a06ac2d0836d008a000c1c583a103360c341cf8141060207cc38b84ff0dfa141c0d4858b089a047c0ea81c1025e143c8d681f9013e66f423a93f5259e067c8f884a30fa618cc4778f6728da33820fcd1ad089a000c170804507420e7c0d4838b030a151c38c8019070a07041b68e2903f209ec14097c52ce24b1c7ba8419050a0b7c7b18fd72376053408381390f761efc41a92a7079e0af498c42df8c0e18ca142c55f03090a060e084b50db6126414241f986da40b45308281110e23d42d584b52f8a201433981f90e0e174a140c36d164509ee75a907104f6431a0fcd02d15ea5fd45ad41f3835207ca0cdc04503aa074c00c81a902820e7c1d08003070a0e2c0e0836d0e2e0b840fc85470b42162c140818505be027ccde847323b64b3cabf84a30df628a418a94b11d421e6442d8f7503364ff40cf42df8352000c17081851876162c2d0854703aa074c2258eab10820b7ccb69281268210641718e53235a568c319832125d2182c6f042e38b4252bcb3492c72f890b7e0e084b50db6119424c9497050b576c46a42818b4211042a380190352070400182e10aba5354b318e5f0d8e3edc28185a908124f3c96392e92f8a1324443809f2cee1f3c0cd819f005204147d48129044a1ecc84190071d4107e602281a9073e0e840f9c00303df0b848f64185a01e3f6c89d90fb282e43520a0c1a50089030ea5c90fc81435c643db84b0812b401481b81871d690246a3d90fc808b024404a804500060c3471c850f0a0e0c1c05081b3145e66f47198d9b1bda36d47068e270a8e0564a4782392c42169498240a1836a542c517409b86ba1d6c58287010509011604d8095000602441868301060e011438b82e1075a030c27f85070dfa61140a088990ee6006408e9505025e143c0da8d0f03de3674338846b266e392439c873701410506001871709fe1bf428381412a1611cc0da815b0a9a1b620a0d845075a000c17083df023a06d439c8d0f03de1cdc724834110221ee40a085a10a4204f45188fa082834c9c252812f0ff9030e0488095018622640a0905c8187026c04a800301220c0482e950b036a061442880190b42030cb5341c588ba11ac33884990c19061600187170a1620ac8fe87f728fa16820a0d50b2cf1026e04a80030716026cbb0866a81430d04580881703e6143204dc0031036024204ac00301220c341808307008a0e140d880950136113408681830042167400c94f10e8a06bc00182f90b3e1d2c38b82e1075a4b342038d930142) (q (ReplayFast.packedGroup 6 0x608447c88f711ea213c45288971106495c22c84550afe4ce40418e7b0d9a1b5cab588d915ca609cbd0902704ea3c8223ac70126ea23ac427893d0a420e944f48ae72ad62b2a230c59104c7118417f84610e36098c47a929a85ff1a5417f44718be610ac55e42638f0e5054131446195aa2ba49b68abe87ef0c641fb445b8876258a228c1771459112e2908c5313ce0e944f481cd2ad631721eac3d504110fde2e583d78b46164406543c3870a291a194c6850d062962179cc1b3156295a171d5990a090b661b582d507ad0a16572817514f109963808a83152a296c19b82cb2e365cb41be82f30c36634c56241cf8e025474474880711d6225c427867715962a3c5508a6509721a6c19b82cb13a6631422b40bd800a1c04a8e88eb112e13bc29086770e2e525c28d81cf017a243c75b925f157e0e94690979115ce2b8c30d87332df24e1432c8302817b114405e41cfa92e1c04a8e88e3231623a427785212ad6073c4878265074a0a1455f426585c62b9a131cabf27d62ad20e7c0050e025474474888311d6225c33b942b17c2526c9f8838508b649fc52886ed02e2096433783c307f22aec34c844a833b1c04a8e88e3231623ac45288e90cee120cab583cf0456518c16c8c19180617f41bc89c116d102f6380951d11d2220c475889709de19dc9f88975070a116c337927f07860fdc64f925f1905028e380951d11da1f4447191c7251623a444188eb112e216442780030e2e4ca408f84ef0b221484a4b85a30872114471083a5065211841bc817730fa233c0ce81990da613b4275826104c6099405189b3039e1f543eb87a30efe20d405e8489142e08144da44618e025474471918b11d6225c42780030e2e4ca409884ef292e19dc0e687330aa20fec1fa84610d2a497ca318c05072a2de43558da32a866194019446198ba492459443298b2255ac19443a58e025474474888311d6225c33b8fdd1a26274481397a1009608c426383a486531c04a8e88eb114a07fc194817102ee620cc308c1088b7526c1c2818113f1114621c86772856526c9f8838502e206042be82590cde00cc6f283f71496112c36689ea889710e433b951d1e9a507c475442b8872224a18dc7012a3a23a444186930c420c6c68944058e3a0be21ebc6e70dde18a499443cf8e025474474888311d6225c2908677140227f4643956b193e1a4c3108fdd1a26409cbd089370d790e960ac858086e3061caf6432988722e642bf4213842617fa18cc5970b950c16165880885ff2af46318ad285f31a4cc1142e3a8c60b6454e42df8ba218843ac42d9a37e60ec0e640b781725d8403980b6857b10dc25c8a42850b4ec4a3140c7a74e47141d240b7a8ee02dc05c82a90052031a141c4cf10c903061ba86b48153030405441e78dce079a140c1872951027e04f909a80bb01e402e426981ce267a115c71b0a790836355826883ff48ec635929a83eb151c85c40ab808e02aa0f9c67928d1071648d81ba833f036c8154185935a083202ec07b1d39004e34286c8800f08e43da40059c6e1bac37b86690df2175c2ee800500ce019400381c50b7a141ca6a995b034a08242ce836b1a9e011418b8002800f001403180610042019c00381f3002606142bb85890166067c2cd98b900b90616002800703e6018401080b3033e0612009c005000e004c0f941c5800a67240e2805500a601442ec8e311ac6371c9438e1683e7071402a80510dd61bdc2eb85d932b665c46af8a211446187c71d401383e6001401080132c06067a0f9c0050bae176449d893112660614380923d0e3a187c2ae9580833f001c002806300c2019403386690df201140ff836316a50616ce481c500aa01442eb85d9124a24c4499861f2c0101760278055288207142eb85d9126224cc0c289208027001c00281c52bd60114009850700ba0eaa009c1c500aa01442eb85d93392570c50e8a332c01001e2c28005038a015402980510dd61bdc2ec800732b6004c2dd8d5f1ac1061630f8d268027197c002804f0cce015400384b30dee1baccad85a30efa34a4ce880cb1241001e2d88005038a677402a80531c12004a002ce3f030a067ca4f800303e60e8c1828007000a3764cd585072b99067e0c281f307460c1400386f9033e0c4a002d49f000a0f142eb9995151107ce0f98507000e573c0f995d903ea0c1400399bd05c507d600395eb060a195c37191a103e60c1417f831883e70614182805d000e57aa02ec6f90bae177417c8002800f061416f998b19e6001cced8280800f061432b86e3000e46846d4842519e6662c14282df0cd21be4ae1805d05fe0da48f78df51be635ac0f981ff05b107cebb0950b089a116c68f4007830a33cc2eb998b05be00141e2804507423824ae18ad7000e28f42c48a5f156e36940fb838b150d001e0c282df0742662c0228cf30bae570c02e839d04562b5c1b6861b056a001417f8adb0cfa4c4c47593070fe65cd452f81f503e60a0c0038e2483e7175c56b867d0c96096c12e923514e62aa4a378ce2830b664c18282bd030a0e9caec81f285ff0b7cadb82fe83e766f40f942bd860a175c2ec863306521be42eb85dd057a0832194c6f9062e000caf48dd11bf236c4a43827914a50c16cc982df008a57aa16fc2df0b6238fa16fc2df06090af615e8312860b35241948305030a3824cc982e28653) (ReplayFast.packedGroup 6 0x15fc43e88971a4243a466c44c1840a16442cd85d918421304c1045d98b220d2437445d780062b722e2c5c50b2216742eb8add1872337c1a492ef2845175e102859b0b2230841028591069265bc61b878d0dd117162c8859d06921c041ae87050b3616442ce85c50bae000c54345d78e061b2c36683490f4a1a24a64858923e619e42eb8cb315ba10ec34b81772445175e102925b1841171612e859b0b22167459c925b16a10f6e3b08a60865b1a4c8d74305860a0f6c647858507b6323c196871117ad0cb6170832c8087084415a804287b71d3c18285a304ca032c55a435980b21712132c1d9001e0992182cab505be323c18283db18922cb41bc91d104ba64e41ac887f32350f6e16f858b156a000c647949b070a0b54a15857d17122cb41c09121036264cc3214305956a000c0b881772936312216fc30519220cb4a0682de865b000c55a4305956a4a746248b2d06ea304c1828003008a572c645862707b644aa182d37727de2e240ba8c8c85bf317c62442bda59a226415e82df304a2b1a16fc2bd15a21c7c18284e7076a2b649b78adf0e0619d42e782df26ee2a7424682d127850b7e15e8ad1076a165c56c42bd91320af416f982515290b7e16f867b0d260c1412e82bd0ba22a5ca5188a1087622b216fca55057b1cac16f832d091a4dcc52e862126ba29642eb82bd14b5175e638890714bd0cb618282150d3e1cacbd188a1115246943c5880f06590b7e18282df091a0e3c10a97a30ff2227a16fc72b26e6175c16f935d15690b7e9b984e7315a4d741828ab7001e157c310918105be18ccae58a808baf0c14343937304ba175c34985d909ce62b456645d98ba222ca2ebc4390d261884b5a84c52ab50c1694e81cd253a2a4494e935d1546295c31085d7155258ec2c2871126de0db453f8aab066e0c122ebd29d14ae19ec3108693098a1af40ba88c3091a1e249b991bd154d172e1f2855f273d15d62e78627115513de19b8aa089ab21fc3c488691d6616a42d388d32545123605e84d514f502f605e8a7314d6551c53482d1113229c4396855f001e38bc27389070f0a23245368a7511ae123205ec0bd09ee29c205ec5211016135453d859727de02f226ac4d514d513de535889914f613561028a6889a70c840a59611052620443dc87e327fe34da244c6fb09fe0c4a23dd4b123bd11d638491ab06fa51ca238c72510ce492a230c69724d1116622c856d059f168c16744598ada003c2c2870f0ec64d749b7856d0aba651c1c581d908b229945718ab106b62a3a22cc38b0652118413b845888c329745428acf03ee15d222cd8f515710e4e21d84a886531c6c38f8ad4863760940654319a3564c0466b42f385e6411217fc5af00b10b9e1738a7b275a2ac2173c45515220e4c53442d98d421b4213ac215215902a627b82210151099644c85970b9662b4c12982b111e0674b68953b0371098e2308aa280b3161402c41cf85ce004202cc31900b262b42d8889918e2098c07996d12f9a009c0e7814284c716c444781cf8b0660aa0cec0932da102f653c8a7114ee0c6c53440a38e52290a02cc58300b2028c57483190b620bfc2778ee5153e09d48a08471078a11540b8826b05b1028e2c18059063216c40ce8263014614842d1832924be3adc26984d527e6116405e988301a61ac44319807004e502409f8f4f294902f6380820508f629a2051c4b5157e10e427785a3014611d49f983c5017a073a131c05904c5067602c83190b6212d41318489033a12d4194925f0bae2acc380951d11d623a44278807110655341e282648baf134c26a93f30bae2944380847a8baf086c9169807027e3d3a0cec4ef03390dc61c283aa833b2afc5508a8f066e0b2c3418a8f14ca11dc7c28d1911d642bc571884f023e1c4ccc2954c81472afc4e88ae680b3160c0ce80a3063216c425a8059176210e44498679304223e41b8904e80b306740518ca118f6175c65f869700b1175e2d180cb27e6339c349805988a22d6a002c00500b1174e00287568137001404d4201800a0802160c0050581160600288de87c700141f14541800a1b6229ec005272d14e60028be08607001418140f9800a03e229ac0052a19144e00297c28a1b001477c4097800a025a282c0053031140600296ce89fb001494a42a7800a0a9a275c00514891396002964e853f001414f411b800a046a185c005061512f6002945c822f001408b44b1800a27c224bc005298d04460028110890300148f1444b800a19c217bc0050df9067618c84890005028e2c183190b62168c065819d01461c0438d904f286a062497940a38006122425a82f702ee028a17bc67701460de42258c87183a10ec34b82d105ee57bc59a444b8e021202051c7012a3a23ac42784ef0b46314c22583c50145122616a838528560eac86083cfa1860b1a0cec00309de16c425a85a309120f3c38d8701033a05dca1a416f827e04c41a2816e833b55ac0e689d103390f3e27784830b461c041e7848181461204a8e4489800a13542698a4509120d0c1a2906e89130e141e183af2a6a04c475e448191d60f14c64447b8cee547447588e3114a225c8c5946324ee444c54e447794ca46ac54743f78d2a558a1f5c3b307d50c662c1831907ed11861028a9288b3244c55183a5039911561c8927a87ef0fdc23085ca84eb1a5482a8abd0872))) (q (ReplayFast.packedGroup 6 0x43620a7c14f2196119486b414f8682199a058cef70a8e3a6c055844d009600d411680730b62055414095dd0a4a120c25d852f21a502ae025803500e601ec2d880b11dee0f2c05584db09264362055d02102aa05c4116807321a6053c05c90211d364e84055440b9f66152c86c43cb81623bdc2a3869d1f66041c1e5947f1d350f2e01a83cb0996434a1e5c0d9006e00d434e8fb3029608b40a787830f721a1a0a7c413029d02c60258035045a16c4a3b90b71d36434c01b8efd0162408434e8fb3218e01240a5810714921efcb5092a7029f432c20c90d70a064352058c04b0b6242dc86994771d3608b486c81b31f661964b4c404ba19a012c0588ff3029e408401a869d1f66041c20587bf0f520f2c74d90d7133666f477b969b21a50f2e86b80b11fe600dc01a90cd029e408434e8fb3020e102c3df814b009601cc03d85b107963bf406c84db1dee126c86c43cb809a08b4953840f0795102e34e86871f65053e05890cd009a00d41168155029e3a6c996803701c2102c24890d2881701ec039822d006a433402580b11fe6053c74d932d21ae102c77b85b12d824362205c0e1006e0554352840b21a51a9620680aa881701342d884db090652443d387931a660f2e20590d50a06432a0a7c04b00e602e2058d0d7029e012c8668073295602c431c902081633a6c7d98035066a0384b2d83cb0a4e43542838f5d016252da1e5c0351f66052c19a822d218e596c87190650f82000c40b9692829f1a7401a8335256e4082025d0d7219a013401a822d029e3a6c01b83cb20421a747d9814b0096434c77e840d254e18e43df8ff3020e1a1e52490c6809700d41e590210d3a3ecc0a5814f1d36113486684652196012c06c81df1ded18e60d290d88797053c74d844d219a00d4116815501c20f2c869846513ee432a1e5d0cd009a103429294f91fe61e8c1e5966f082f1a9c77b43cb8d4e27820a7c44d219a00d4236847321a6432c1e5814f20410f2e86680350d3a3ecc0a5804b03be3dd20fec9e103bf06ac86c414f82aa03a4025c22d13ed00d603b807300f642fc6c6824d04aa422c82f90db03be1a948108035082e1aec86981fd219a012c22690d708e6432c98c83b3079620ec41987e9107e53fcb1e8287090657d44f0404ba1a6095420b824d20be01cc03d80771b1a422c86b822d00e652ac7f9804b02ae053c31c404b81d200ec02587830f465a6c34341fd806a01cc05c90bf049a095401a90d721b607f4239991083fb42fc12a8035082e093482f803b00e601ec03b8d8d2116012c35290210d76434c074822d0d821e3c3ee81fd05c2000c95446c18292055c0a78fb321aa599c7ae46bb806a01ec2d894df21ad105e86d85b10836105c8698ddd219500d601a90be84333a6c81080b127420654b2890c4806b1a948108e9b049a417c01d807300f601dc6c6908b03be095411690c7006a3bdc10c8fb30d7306cc86c4219845a01cc03d80771b1a0954126905f2116077c01d86a520423a6c86380351dee038486d814904324354b1887bf0c1a1ad67f986a78362436210cc149218e3a6c070825521b601cc03d80771b1a422c126822d04323d74058866b038d086682f803b0096142c8658417254e1e3c3df87dd0c1a5bb47f99651113500d6070908b0096436c04082932c921e9c3f2950f04320cac2fc8ecf1f6600d486a815731091a9634e8fb3049a417c039807b00ee3634845839f23b20d0c862832b000629f41788f5d23ce3fcc9878d248997132c3528e9a89971a9c34e8fb3029608b403b807b01fa1ad486d824f25be417c845832309963fcc08381370f82205c4c98f5d0a1e435a265c3350d3a3ecc0d18ef7218e132c26982e131c11ad619a822d0d3a3eccb2d86b51eba4e8c34f94b68d6b142c39e90d48d4f0cd411690cb0682436c20b86b500060b8435c86a721ae141c9a346b9806e1a747d9814b066a01240d18ef72cb60364b1a46b58d3a435c19a8fb32cb61cf4a5b8639a1aa141c7ae434180ee01ec07e92df21161a747d98341020e040c7f98f5d0346638477b90c705c2134a1a0c69d1f6601dc03d80fd25be422c191824f20be077c01b814b045a012409b87c10f761fa440b822f13260d041438f5d05c263840998ff3004e020c863878105260ecc77b863921991a9e42086a5b37a435a34fc2e100051a760d490d88d3710bc96f45b1a1ae1a942d88fb300a2157434e80588b63435c34d90d30b62436234dc69f21aa10643538ef70d36435c2d1805900aa433429395092bc91a7e34f90d68d4f1a6c86b804f0d3e0162352d0d50d3f16bc86c411b82365e3234ec5b321b11a6e86c85b321ad1a1ea3b8ef68ce3124c9e9466b8fae1ebca5a4669ad3a2992333c41721b5197ea858e9a8cb31064206841321aa433486584a50a6e4f4a32bd50b1ded192e08194c505de637a321c2551b1119064d48ed68c7b1a64310929f304d18de47c88f7112e220c35e98fd0e7d185630a856a8c530d3470a460d820e0cac09b40ab8102011c070803701564bc2303c291033d0fb619583ed2c9117fe21898b300f90bce77783231db1048609082f28be7114458845dd80b2171a23dc24508f5176e02893348bb3167404745d7a936000a2e2c899011d0b4e169877e8983166c2c8859d0b8a1304659843b06921a5c2eb838b232e2b7464c853f25de) (q (ReplayFast.packedGroup 6 0x5c81080771f6605240238ef721b206c405887d700163a6c9d092028017011c77b80172042007c86990d900ee3ecc0d88ff3020e052405887bb026e596c0b690c70c1a422c3eb865901d2012400580ed2b82362c21490db219600f43c7823b20be012c0e340b1a1ae141c3d780471dee005c81090d903623fcca758f5c8123011c32b401f802e408403b8fb3008e3bdc005800102ce05b47ae90bf218e007c3dc87d532e6197a03bc0470d723bda023c0771fe6024400b902121ae141c7ae804701b602c429090d9035e57fc7d940b1812201dc7f980b120b23eca058c091002e408486b85071eba040c02380db01565462048c0170756024429080771fe643640d78fb3002e408486a8157008e036c0e390650faa596c3dc9651117e3d72048c0771fe6005c81090d70122434cb698e9b010243540ab80471d4e436486380470176002c2d884830b423f9405e92cd052608a48454091802e408486a804701b616c42d2841925d61484047404780ee3fcc0238fb3035e4362023c0172042435c2d8804721aa141c7ae8193218a011486c404780ee3fcc00b902121ae011c85f82192da6434c0a480db0b62169420c80190a421852023c0172042052400182e121ae01dc7f980db008e16c405880910a0e435408e90d32da63a6c0ca90c5061a246440a96210a1e432a08ec1490b4a106400c852125f604f2048c0b100060b847ae80912c2902c619a81352cb5026e29096ba80ef026c03b828702e202ec00b800b1bae431c0da8293211602c4085983104526564a7d40b1802e0eb204dc171002e408406d8f5d21de026c055c7af0fae3d4a04dcf5d002e53ac810407782e2005c81080db19fa1e8c3ea8077002e408467e809b02e202ec0db87a30faa16c405590bf2a6643140228017204233f43d187d501363ecc0a494788157005c8108cfd01363ecc0a487a30faa036c0e380172042000c0c483072189026e04d8017204233f43d187d502e2036c05d85b1037602ac85f81552a66071c02290c4815704740858dd7131660c42a282f70a22435a04dc017204233f43d187d502e2036c03bcf5d21de3d4a025c171002e408400190a303120c3486240178d3a3ecc86c81a503563fcc77b90c7020e012c84582a905260cac00b87a70f7a1f945249615045e42fc7ae905f0612016e001848c802f1a747d990d9035606947f990c7002e012c845805b21aa3bdc14980870b62393c06280d71eea120ccbd90d280b70cac77b82930a420534293860d219a1f043df87e90f52393c02d8f75043a434c2fc96f68097005c290869d1f6643640d28ff3020e06ac77b80490016014c025809b0062077410681e325aa417c203803b219a149c86a80771e11026e029800b1e12012c14380170d3a3ecc86c81a51fe606ac77b80490016102404d90d50a4e43342108425083e434c86d90cb1eea00f472787a72dca5bbc85f823b0ca2417cafe82ae813743640d5800b034a3fcc77b842d0852108c86990cb219a0eccb43931a80ef021c216842921a6432cb4d83b32715012e02590d502d6014c86c81ab1dee06947f9800b045217e40ea8f091bde10b421490cd21a6432c1d9931a809743640d28ff303563bdc043869d1f66041c863800b00ee1efc3e58a49217e088c01481d5073e4314059804b0c5101de00b85210d3a3ecc29390cd00ee436c86c81ab001602ac21090d31eea026a055c0531e1101de21289a50c160a6200bd0d9034a3fcc0d58ef7010e1a747d98107218e01dc86a82950f7e1ea400b90d31eea5a6cb248e4f017e4334845828709063d5c86c81a51fe61a747d9810700ee435414a87bf0f5206ac77b801721a63dd486380872c92422c727828721b6026eb1894b120bd005e34e8fb321b206947f9810700ee435414a87bf108606ac77b80870092002c04d8409085e109c21090cb219a00f41d983eb002e17e476781dd044d026e86c80fd0d3a3ecc0d28ff3020e01dc86a814d218e06ac77b800b03a63c24aeb908b05520a4c195890902ee25ea03bc69d1f6643640d290c703563bdc005816b013602ac07e8076815743640d281ab0136002c05580551e1102ae86c81ab21a63dd434e8fb3034a3bdc866868f03fa1034424850b1eb9026e216842908461a3a03bd5d700fa422c15482933389012e0c78e9a806b078cb40400b806a0cd41d6800b0c723fca005c00b20421a747d981070b62026c047804b016205c403b409b8016408434e8fb3020e026c02590d880ef542c0df404b8d3a3ecc01a814b0a4204e43e087e900960cd403b807300f606ac29b8ef7218e4d1c12792df20be422c14990848137002c810869d0b6200d419a8dd70156435486c83a72cb6157c04d8a968157002c81085b100f65352005c0b10156002c23690d68017077c77b80db0a8e00d40aa80b1015605c4025822d0b62434c005808f0a420a0486b90a308e6053c28383408017434c226822d0b4a435c86a84732196104c283800b1eb90d0643890d5219215aa140c52101b64bd420541dfaa1602c20a7c46d08e6434c1e490ca816302ac2268171006a3a6c0589021274205543cd89568163077c74d80ab009600d41168ef70162408434e8fb30296041c0a78d010f7e1a1a0a7c69d1f66052c06c807700e601ec0a790d30836104c20c90db2196435496f908b06465a2c24193d30a6e) (ReplayFast.packedGroup 6 0x18403281f9058e0dc410e81c3000507e6036802100a60f2410d85a083870694a4d40b5897e30f2036c21d0047000c1eb940d03f1008601081d900421644ba84021843a0084022800d0bb500860e18023043a018c030806500ce01b40108b53002101b60a0804f00aa008cb158a0905022772010c141009e015401080232c5601b450a89dd0b3a10aa036c21d004601b4294850707cd01b62778141009e01540e18021004658ac10e80510532373499f8379080e00961bf81cc80470084011802505aa08740e18141138e402c2c5850f12f20d8a012c1c3043a018c030806500ce66340a8402380060872010c21d004a01943b082090042008c03680028047018c011940d02650086010821d00c21c3c9b180b503860ab4031806100ca019c5a941c3843a0184010802500ca000c38b82cf034a1674a4d81c3071655649b195cb1d1602d42058209058e226a0e1c2cf0b3a050402780552c560704027804b0282015420382f306820ccc19589bf03862732203ca1513da2862167c21d00c601840018141009e0154b15806500ce562c5a98385240209ac163814100aa014c027800b13ba4cbc4be4141880e0b3c030806709c2166c25d840702821a34167870f0bb600342c48766880f0b3c25d84e509ba101c2dd85da89bb0b3c25d806100aa014403385b50b1a26ec2c384dc89cb0b3c2dc85c10bb50b3e25d821d00060b3caa2814089af018c030804f00a201940338b530369129eab784a6897712ec10e83d703b25d421ebc59707ad12ee030806709c212ecc1284d7149e1a544f281410882015402784e52392562c0b8898c89cb08742cd8b571455135e10e84bb09ca135c1c0895489cb08741bc84d7897619dc01180210306018403384e1096a0874ac598450b3607045fe8018897712ec10e84cb870a000a25dc06100ce1384265821d0976073a265c21d00aa013c00193f129ba526a25dc06300c20154011804f00ca04cc9f8942b29360b1cb6c81a50755073e0e78fe6894716dc2de918285cb0144029804f05ca25c4025910d05264272248c055009e2772215c42b149d102e4b5840b12a1119e34a933a88930524926444780aa014c0288fad214a149c856442b939208144f2441ba2fe47fc8b44417a3821daa205c20512a9101e22c85c685af65a4c1282d685331cc414c43eb80aa013c4e743cb86565384b2443c99a223a2c27e43b7897e45ea1a0c04f009601540288c0d1fa10cce89b8485226108560e689b1042a25da179c04f0096015402990a5090a42aa16bcf11137226dc4e285cb137d0a6e380951d11da1e2414d8a2306fe281214dc55f09ae3f74508429989de671a140c4c113b109a64d79158843b087449d8269057a353a134c21d127602141c3826902e2465c215891c84ff19d47df4269843a24ec1c3808500c60184032806729364a5c4859371122212344ff8930843b08744a186950cee548410e89430d2a19dc031806100ca019c488872704d2526c48583b7120909a64888917043a250c34a91c3120908bea459204843b65a449986930e9e014c027821d12121abc15482b3120a0ad413594bd235d0876cb489330c420194033863b00a6244410a90b484331a144e0848c80671a5cc484001a7e6516c218926f04921ccc35497a709de17540b0807d2e6e13bc2ea816128b61ccc35497a7086249bc124807d09a20004a2c951108ce1c4c223844905ee045c0e3803305b626820fec6471ed1077ebc38754838f1c5c6e282f6836f162c28a41918bfa48a445e80d30322409c12c98e883271a2cba741918ba21a4c31085fd114248a445688bd086a486209ac2d1071e098434c98330c42609c10a8171066622a409a878b053606fa0c4c70114a2547447588e3114a4a2c7598a97304e2b420b3c7a91c9d055634b84370972122a0a7c5b305fd04e643e88f9100615ea092c23d04821afa08ed00d22360d840c4947f208d034627280d081db0af456e86e914be0e1c3b08a9915ae54a4a068a8681772684937945b05ae4f12058c87d11f246c204fc04526ed024636f909e80ef408c093404b938e01dc7708e4d00c6008c0128065013e04cc7688191121a012c78382f10121012e0258eff00a63bbc0288ed9073a3c2c134800a813f393403b809f1dc2012c77f80511db20b8405883071da2040c0c881248163014476c80771dc239340298eef1e0e0654488832b1e1501de726804b1dfe014c01180771da24e7418483071dce3c1c13f83a300160aa4997894680ef012c77f8053073e0e8c783800b0552065c9978908809701dc029805105e63b640a5804b0f8204f2025c04b00a601441798eef04663b640a596328097009403282e101220b840254091840e3b9a03bc0511db201547878f1b0a4e3c5c290806300ce15dc2d78f188097018c0118d2a808f0c24b23401f8cd63d4a00bc6030946536a005c0471dee1ad40238ef70096434c00b902101223a6c070801f25c6002c86a80771f6605242d88107030e255c22690b7219a022e67487a08097024400f92e30016435403b8fb3008e3bdc00b902100963fcc4f1864d0a42149c86c96252199012e0238416803f011c77b801f01161f5c00590d5002e408403b8fb30292435cb0190d301d25a7a00fc7d7002e40840238ef71d36038400f86a72741007e00b902100ee3ecc0a481c68017))))) (q (q (q (ReplayFast.packedGroup 6 0xaf423043c98b2e07641e485c6891f494c17144619c562b52141c595050510d62df8058885700cc565440780062ac21fdc43b08c10f5e2c6941282730f5c09c43e3898a119a16ec4411a2d0b6e8948f8f032e3b2212cc25905b64dc4ca3929d0e6a0fec1c3925305c613c427580850e1e1d2413f98f513960f8c2ae83c51e7509669b882db070e465c387808524a60b8c21a82593042189cc7a89cb11f215741e288a5112e2ab4994954b0bde320c16e8407170d09661c399470856651cade80850e360e1c8cb932104b2123c5a68c35056e2512247d25116223054782825b08725e6212cc085328e1a542e78387232e2bc45b78b8b2a5210e45b082d527e220f412c8796886b0b6c9b8994707f729841fd838719aa30cc0ba8ba508575ce400180ec87f7021438d86950ed623ec3c488f524ae23dc44188f9112e213c1c3919707f6552c60b8c9b24a25c6c5c6942b17b50fee8cb93c10c422c0c56f42dda8564a5cc70827e85b70e1c387842b086a0b6c1298245091d0b6e21a87490e1e10ac277873305ee0b7416d838726e20b8c1fd84911d2215bc2b8945900da088c30b4491a52e61bc1b3448fb16a50ca21ac7490e1e10ac277873305ee0b744ba838726e2556432a83a70e6613bc30c8555273a50cc308824707f65a0c440442ba81a0e1cca391972ab2197432a870f26e2498c215939b0dde1bec21a83a707520b0c16298e1088e146c02e94d4888f15e4bae93d8886b1bec3778e830aaa52b479d85790c2110ae1c3870f26e25664aac8655086a10ac377919e886b4dc41c39599328e465caac86550cba498c38798e1233e1bbc37d95950af2146c21194d4885756548da86130aaa1094b8083ae880f1884c138f0516150fae15d848c863b0c7495142bb80b602ec5bd82bb16fa157c1f58b830716101c5c28c77232e2dda203c2bb16fa016c1f58b8301762dec2af800f2a8a2bb44258b7687d702ec5bd870115da1a149f58b85304a547c5bc42bb8b4602ec089848c817702ec44c8b8481770aec5c180bb0b0a101c15d8b83039a18849dc99168177101c0e6862101760aec5c18b7d32de23e444b92450bde13bc38783eb16ed101e05d86950e66101ccb788f905762e0c5be88970bde2dfc386874907ae2ddc2778589232e0f7417b800d289d101e38d82bb1706101c47c88f7260e220c2c284ef0e1e625c9b78b7e880f65bc05dcb790176101c05d8b7905762e0c310858508b2188c5bb867916ce10ac46e971b0e222d72215c6210b1a1a54452889730ba1af41f084b5081763042a981a705f102ee05d840b11f26082205c2bb17061c3c277862116fa148498388a5112e6174aa5936116ee54b41f5c589232e2dfc006938c81772de415d8b830e92073439984ef0e1e02ec17b42bb85762df433b87010ea223ac4718897231660845c283a5304a2de21d2c7010b5a0dfc174950685770aec2d1852112e60fac5bb926116f20e94203d3f303990fae2b682bb0b22076417c84b50e3619dc9c0862316fe2de431388452ff50aee63c8b84857316441a042618d3213140f985a70b560aec15c85690ace4aa212fc69904c215d2044c08904c2097cc6b43e7897e21dcc4543d78872131487443c983b2226400780588663123c19843c18b1a00021accabd057a2afa000c3fd00010aae38082aa838f1d1c45d40218042071a0a7c021029d0d5601085fe85ff008417f434180421772199c0211a590be6010835880b3008402c42e380420b8a179c02129390b9601087ea85af008478442cf804214e214dc02130990a6601083c085130084795428180423792134c0210ff908760108ef48437008469c42178042156a10ac021133107e601089de83c300846e241c38042370a0cdc0212d1105060108dbe824b00846d740b5804236aa03ec0211b4d01b60108da280cf008445a406580423672031c02123f50186010807c80ab3b1c3ce8f1880a71d2c39884bc80a31c0433b875111d2220c4758897114a174434986211a263f7438e90272f42014409286bd02b210d4b7e88b10fc60a240f0821680a31a4c31082f92aea1af2027c17711c64a2c8e38354809720f445e402180a6013c02a8141009612ac010821d00a200648bc935d13dd014e10e802100a60064028c04f009601440ec81bc80a7013c02a8141009612ac0108053001e018c51580611429018ecb4804f00aa050402584ab00420a6a030c04b028201540278051097e09a43204053809e01540a0804b0956008410e8053140a286450a8e950702256a029c04b02821242025c1f9034a08740368003004200640a08055009e012caa2838b28a204744e189ee809707e403680210282014c0288067016a65a402583a3274e0b5c0058f63033611f2025c0b50b3e65a4031806100da00840a0805300a20194033804b0b16267416b921b1bc230f45078e73216902d60fc81c300a6013c21580b507460aa4005932f13da264205ac1f903820874010806d003219dc10a80b5080e0de425f8bfc816b070c10e802100da00640a0805300a226c405a89d4842b012c0e1806d0042050402a804f07d6162c22092e9095a1a4410d89d70a520854223421b83f208740108053009e0de4a9382e511c60e848c5800b1e1a4cbc4c8404b809e0874025800305c2014c028913f21623f7c26990fe83f3135c0e1c21d0006) (q (ReplayFast.packedGroup 6 0x5fac315878301c20e8c81843c9ac46036478343b9882200dc071823f0f1e1e0c41a883f131e0ebe30f87aa86d303a406d912522365814783430ba24a148488f82fb0ad666f499f42fb883266f488d428f80ca5eb2124d0e50466090484e93f9225505fe2f49930822f103c20a911507724442080d12b1e5e078c2f582491bfe040408b8fc102fe13cc17b93b52e2a5a042fc911f066244520bfcdff1e5e13cc185414582fe0b8a092c74d0e920e340908dfe80f305b42bb4063a436018c38983dd00f21bcc86e851a80f3049403c8144824b1a2c38983dd2b26486c14797c5024a2e6c014896d01650b065a5848c833711dc574412587ba1a2c90d87132b260a3cbe2950b00c60f242c491ad0882113417082030336475c17d814500ea10c421293f526a2446425596e7095a04941b486ad00160b040d4932f07d6123429583790f2a3dbc888911501423f02160c00b00220b02147c42f09a201820cdd1ad0406018c1e4868b0e260f74ac9929124361104be2950b051e1274a08819b084a4fd488c87ff09565b9c092848900160114160d32f09190a3e1ee868b2f8a542c8d6820305c2018c1e487132b264a4490d8441028a01d42048431084a4fd488c87fb0ffe12acb7381251e5a12247748045091a002c3cc95f3051d05161ee87130325018e1e485070b121a2c38983dd2b26486c8d6844d075e10bc268846d00c601840a2813102b6058c5cd964705821d346a8838d29e204846fb8d871bb636ec6f88d6d19f608cc20a8524858346b490d842f0d161c4c1ee959309a20184098816300c6110416086b111990ebe1ee91ad0d161c4cac997c505ea3bb490d830d06120f5407b80f506120c341d743d5aa1644641d342f580e204c417a80b287931a2c38983dd2b26486c958842f0c750f1e01883d4877f11a4a3f43318f421f0c29387aa839315ac0e48521003107a61dc96c90bce5a0430581e9077e112a180c251084e03fc02042658dde0c0429e40ed811e09942ce8331091a03b455493ed15b204d454c433184ca4dcc047426595322b7434a80ed155212f48e18a5e81db297c54c84bd0e0203b4198848d28562a1c227833723561b5447488832e365e8430d8ad904ca05cca2d808e86632a643a6817515b20cc416a9585011d0d6e39782ce866312f40ba8ad9056e1a64390867701da2a1c227833723565c8c165956311d623a447184750c3618bc3168897101a462c13286c324ee131c1988adc824b5d34abc8124838f071c0b98abf0d2e19dca9588eb112e1af430d86270975071e0b981c70c424b341a8c61b2bc6486c55d41c78d2e1c0433b81c6851722641e441c7838e1af2132c64f156d05ce25c84d702aa05cc13292610972135c0aa817304ca1c049ba936b13a223ac56a8ae7112e1ccc532993f26ca1232132cae90cf21a5c38d97fb11f2225c21b8859090e0f846908ae10d7a188457287130c363b949ea86ef0e662b4c254817114c6519cc9f848c83ef07641a041f38b2e023a0b9c17309ae12e422681f709b207cc21b86970cf2163ca0a88eb11c6216444b928b090e1af41f0861b0c425ef49ab8ad083ef05cc0aa84d7097207cc0fb82618b2e17620fbc44d0b4650544758e1b051507ce0b981550b2e17642ce890715a505ce226817309b20d6a0b9c44d1132099205ed3730179055615e808982e658ec0b9874f09ae10dc34b84b9089a136425e808921d221f444588f932de24f44a08085156248742bf85a70b561b5c0bd856902aa0d3c1a8910682ab10dc34b867904c222b40cf8154811312e426b874f097a07cc26b874f097a17bc45c918b32de250433c8437097222ec426845711861e2442992570d2e36541e3803d0c4e173c324848b0b5615a4040921d0afe0fec2768089033d07ce21b86970cf22b8c495892f0e3665bc6bc8b1311f2119c2b3856901ce213c42c889713d2121caa5898f0c5e4eea0b9c70f0e9e12e422681f709b212f471182bd02e600348b88569070e0e2c3a784bd09ae10dc34b84b90cf20a2c40f887d111623e42d5996f15622994547857f04ba55240bd81f3115a181c0aac85502a90d6e25c917883ef12e40fb875d029e11348bc8f432bce01620fbc4d70d2e12e415e8387071613f49dc835b14ae29fc0fb8aaa86b7076428a8a65151e0d6c5714515886e1a5c33c871b0a2a097453087030c4e18dcbfd4515840a1a5c2ba8a9a89fb113426c84b922e90a2e21b86970cf2213c42c88971162115c999828b0065139626c8f430869137630e8a4289af137475b84d704b22b2226ec4d7057a2b2226bc74f0972113426b84d91586505447687890b56169c0e0855d0b165a9a26bc4d70e0213742c7936b1581135e26b84dd83fe2b2a26bc4b90cf24ddc9f7848d158e18f454a44b9889a4a6425c84dd1596165c25c84dd15964ddc2468a9527de2b1c33f84d689bb07fc26bc4b91592135c3b482591d6d135e25c82bd1595134e564945b15c912f60768ada8933001424c8608863b1c0426992050c3612f438f855f0e861d4447488ed041e48fc18e84d489a71c0446b92570f0e147c95544bd8d0619f455f84bba4362b8a257c4af159a38ac56a83c9801e0f22257c46115a61c0433b8e2b15aa609456085ad06fe54741f08ad111d65ef444b98b0892319dca8e937d11d61b5cc6c41f78e0a189c0fb84ae88c3) (ReplayFast.packedGroup 6 0x3ffa00dc0411f82041c00a80312236006c02b9663002a00c488d80411f82447c3d09129222a16e436d405780be00540b280411f82041c00a80312236021c041805701b2037475690c500ce0efc88840678062446c00a8163028244ac3dd80411f8202b484e80d7222a108403397e881af17ec19840ad802a00c488d80fd02c601047e080491bfe3d3c1228421222a0ecc19887810bf2077411282a3053a125cb7d4083810e01047e0814d0f7e1ea43dd8107002a00c488d80fd02c601247278287010643140a0912b2c6241b41258061084e10848889115007a0ecc198837b0f0217e484e81dd0449020e0208fc1029a1ea400a8031223603f40b180492c82427434d912b083a08fcb108d01222250047564031803602b47ff808301ae005407d800b01de3c1c07a8ead006e421c88f841901b6120c03a8485222a0ffc01880730392393cb208287042b088c84e41c9802a020c07a8ead003602b47ff80d701f6002c0778f07006e421c88f841901b6120c242911527a64444229807507fe0ec43d388370bbd036e0208fc1020e52443d387bd2dde1e8411f8231222a02fe89591f92139020e84380150106059204dc1ab2251020e88f841900823f04024809b029a036c75694f90f4603940568fff0106449400d80be81b7026c892911f083201047e0814d015a3ffc00d80490a1e444401e950b1e0e021c06f87830f4602fe05f9129097e036a04dd125223e02b47ff801502c601047e0822d0a1e444404d912b1b12445413d8165a25204060d58f068137090404d90e481b7053c04740ad8102005200dc015003602060d29128803744a400a80811ffe02b488a91250a92150c0208fc1020e006c8889087223e1054290801502c637fc2e9871706060a54240906d0f7e0bf487294c52fd6035c6c48253074d02b67ff801b22220ecc0208fc1020e421c88f84150a42005414a95e506621eec3df88351086177c1e68a0b089a187c24184b72256446c07e982e810316cc8924015802a017e843911e802b0054888801b8a1e449200ac55d206244a4045801500823f040a484150036431407b805f010243940b280ad0c86085488a933f0a4e0ecc6e595b11ffe1134a5540ada256026e11d823520da011c84e408b81d2036c88d8f0709360922040c01501ee37fc1208239046644ac836909d03c6181428691f6803740c4073805f047a006c872405f8aba005418083c900823f0481881490092588443887db082a072200dc23f046e08c4836909d061204049ce4015a25201047e0903102923ab407091250a0e143c88f9111082a005499f805f1ffe0ab408380810136006c04591148037002cb7b801b047e08c4895860b2139006e020801b1f81026e04091250a0e005499f911f0a1e444420a90311d5a0384180912900823f040a4804901fe026c293911509261084ad783ff0536136c89583b121ca113412092ba81370204756805f1ffe020c81880411f82041c15695d50f761f1c0be8349095d0206756805f1ffe40c40208fc1055a03840a4809a80bf44942838015267e143c888911f1d5a0c0489480411f8240c40a481b11e0e020405682670616443430390c501fe56bc02f91e12229099e0208fc10292099a056c0411f82124cb5680ac84cf01047e08267221a15f496696f7222a017cad799a10016194c84e430b802a44a489281b11e0e0434283933f0a1e444488f851109fe3ab41808dff0a4202b41859115090252b4872800305aa136439e8745030611ac89596c90a010c2e88f80411f820f8402f8dcd085e18cc0c984d8815b120c249966f2112445200ad1250a1e44447568301225200542268453223603b40568018802b4494283911f0a1e444420a830100823f04818814901da006429080152b610c0689482ff22490bee3389110802b0054af2429381d20a4c88d42f781c20da4756429381c2036c1248ead1e0e133ca3b42499bfe039c07080db218a3ab478394772bea117c237829e80830104894415fb37a04aa026c5bd224901060d4903105f601340af8249223e4cfc1d481af1ffe44340d981571e0e021c30390c504a203fc020819f050e0a4cb78909c849306bc7ff9031075e44949d785071edd057e0d78fff02be3dbc0829031075e0becb13415f809a567a0add0e504720924836404d809a056c7b7803920620ebc09f830a809b0f540af815b1ede14ec88f854b222a103c026903102ae14841d782fb035e06cc7ff910d1e0e39d497581050c0e4cfc86283010282444489580770c56350a0adc3d50a8a15346ff9031075e0bec290853b223e152c88a840f0772056c0ab81af03664bac7ff910d1e0e4cfc73a91250c0e144486282f701fe0a6c17e861887ab40c41d782fb0a4214ec88f854b222a103c97583c9a67e66f489243b99bfe00ec83683032b510ebe06d81b31e0d056e0ad830ba1ca14ec88f854b222a103c026903102ae148417d92eb29ca4cfc86281412552090489542fba06237fc1d795a9035e06cc8808717055a151c783911f01b6055c892850f05f613fc888803d07720c2c2a6887106060bdc953906d05fa08e487243b9ab3e0ebe0d7801080bf053429391112256104401b8049077243141d7898f106620bc41f87ab141617e42fd8625090642741e4805e875f012489591110a4e05341dc90c50aba104401b83af107e))) (q (ReplayFast.packedGroup 6 0x2b415e8120815b0e8404d81210e1e46849b1865d27625c4c0aa408b80920e8400b808331ca022c0568363018602fc04dc48d08aa026a05fc3a1002e020c04598e5015a0d8c06183a30092456cb2381d901da0704151812502421d84387876326c64ec400280bf0102578c8408847336e3b2a05fc155306e075c23040ad87460e8402480830116456c07d81d31e9e1024c728245002e1bbc0f593b5102617e402e80ad24a60b8c1b383b107e206840d29169083634bc7f040ada76a1bec37786e702421d849b184471e75022e07d81d31e9e09141d080170746000c0cb847b06260c3c67782a30dea1bbc8fb805d0c6214344ca4049809206948a04049815a022c04183a1002e0e8c87682ed03b20124802810513461eb43d187c501423f2419286dd0a42030c8a0801703563c2c043817d069e02fa061c24507464b3415e8cef024102fe10882b50b42120c0628287241e11ec54740ad874602ae29980a183524502045c0830742005c1d190ed05da03ec1e195990006022c29981a123ea4734b9f8a5281170e8c1e183a131ca591c1b381a522da3ac2041c0831eee0e8c18f8f6481073d5404183a1074602840458f76814303ec0ae8f4f048a06a4001847b062633bc37a86ef0df608041fa805d0aa1022e1d083a322b6591c045409b871e2ac2045c3a1002e020c0d08f37069a0e8c7b298e506ce0c3c7a882eb14fd020e7bb8f29074607b2040c7610c6501de876913b0e7a450a033c6e71a95015e8b691f4809b048400a4049a00a06347bb403f8f2235c4cce403582e6098a018d98f16520de45ad401f94c20dd41c08c72803710c496f4015802a005c17b9030802f00546ff809b1e0e037c06c80dd22363ab486291290b721264892401580823f0400a8f6f0206051c041801f223e01047e080350a4e4454290801b223644a420c80151ede051c01c80491bfe1ecc953803121ca192c119823d048241b484e90c52256078c30589a5002e05fc24f829d089500c60208fc1009200547b78039028e007c88f801b223610643d992a7006a149c88a852100624cfc1d1800b047e08c405f4035803e447c0208fc1002a3dbc081803f006a1eb201fc0411f8200547b781470206020a01ac7b90529006e89480411f8200547b78103028e00d481881cf003500d601885a3006a1b6c88a4035806a00c42d1801f223e01047e080151ede040c0a38049081e149c040804d01fa00fc888805709b2113434f80a080af01047e080151ede040c0a3950100ee1134315982f225500d601a8041003e447c7e08057222a149c2418f07002a3dbc03388488107049c34f812880cf007c88f840f222a015e2499128806b00d4894403f884e019a01ac031003e00d488a8057007d019e116815b02d2018202bc01f223e01047e085270356013600a8f6f00823f040e792ec806b00c400a8f6f00823f0401a92ed006a12942d1801f223e01047e080151ede040c0a385212c4a444409387b3107200fc07984212d2a136c1d8844d0bbd00d600f8035007f06ac99f40358362015a018c015006a00c42909129007e00640a7852322da262201fc0151fce0bfc00c40358062007c88f80411f8200547b781032bca007c88f80411f8200547b78103028e106420a841d081e045c88d9111225644540e782f321ca00d409d87bb0f5e00fc98890fc807f592c3cf8465131100d60208fc11bfe0c8c0f4909c806300c400f911f00823f0400a8f6f0206051c6ff886d024e106420a841d081e1eb488d9111225644543dc952503d24274195910c8063007c88f80411f8200547b78103028e012429091290a4e445409387b3006258fcb1082fb223500c60208fc1002a3dbc00f911f0a4e44540189031296e0ce487283a3006900c60208fc1002a3dbc0819626803f01047e080151ede040c00f85a3006240c41499627003e00c400a8fe7029e44a201ac00b046208fc11b909d225600d48364031809a007e8948067034a00c488d903101d2019c01f8015003e20047f3950b0a063c1c88880411f8200547b781470092000c886857d05c243f43d687b30f461ee4b5083cb045a085200fc031223640c4074801e80cf00c488d80151ede3ffc033903101d24eba033cfff007e00c488d80411f8200547b78147009205ac0418523025603d42818067222206ac00184131e0e44341708355010e0fb487e912b213a1ecc1a9907281073ffc0208fc1002a3dbc0818147024e52dc3d687a30f8a06ac783910d010e022c1c78e14807f00fc0d280411f8200547b78103028e020c09387ad0f4600fc143803122363ffc080808b81be393a041c03f050e00c488d80151ede01047e080831ffe019c0d580031e0e0b840618e4e8107069401fc2870062446c0208fc1002a3dbc0818147206203a49d78fff01063c1c00d8801011a000c170973921fa1d143d682890f4605b401f8fb72229020e0208fc1002a3dbc81880e90206051c00d80152a162002040c0392c164a9c00187b32d19019e07280df1d5a542c78340579ffe00547b7815f0a4500c621680150062073c0b580fd00c2000c76e8343074d00c60188521002a3dbc02092ed1f8100c600a805700be00c4894405f885a535202bc42d29aa073a018c0411f8200547b78103028e40c4045801a803f01047e08015003e3dba00dc0ab024d005600a801b0102) (q (ReplayFast.packedGroup 6 0x238c476930710b24a2c3c4808719ae04acc128ac1158a13bc38983dd235a079c0874087887612fc2f18b810d2e15fc24585ab010e055c0cf412b91d2220c476871f0abe048c26a4129b04a049e52d84bf038d03962c180ed0b1200fc5748a63024e2b4c9b993ed050a2a7a05ec03f0b0603b42c480bd15d203942578127b04a0ed456440e58b1202f401f8ae9155e2a7c9b9859d27da123409a8ae4817b00fc2c480e5024e02f4cc88a6515961a1412e946d2aa2238c36b83fa817b049c072858301da02f41bb8129095e139c380946d0e3e157c476944305a21352094c25d06ee1a149b9848d0e0251b40ef88eb32a22a5205ec12701ca296c3808c6d14ba124405e412781ca00fc52b8ab1154a160c0768701287a23ac44b83a481cb039401f80e9b04a2ac2072c583007e039424180ed089a0ddcc12946d063a23ac56a88a509de166c0008ae700c665e4571949326c21012072d82514c9037e2508a5c814b1a8c38080a5164900fe4f681290b1200fc5318127091a1a8c2c48aaf0b0603b449a893901be2b4c54f858928c623dc44188f9114a039407493152e362b944ba811681d31624a3188f71106186c39e921b15c21a049d482d909a50396091811712ea2b9492880e50c36486c57040df8e36518c47c88a51faa21a43c484e711ca346c92c855f293210fc21e852d082e16a42068149020e03a40be87c910621ef43c983e9026e189406f41278b12049c094c589007e2abc5318f87304223e498388970b0603b42c4942b022e335c570868b24360b7430d973d1591049e22a8a9e807f1624c7c83490ed21624093803f0c89049e09383490b122a5452a809d0432520c74a88e3095e462c10b92b91539049e2c481270692027405741278d420d248e1969c822f042c08b412589de0002085c259151a2d040858a8f2536042cb3d8a8e822f042c6a98a8e822365bc92085ee8217042cc128a8282172264007810b01da07cc0fb410b94fa042c2468899150a12fc34b92cd151610ec1f288a30c01042e44c8a85097e473c397845b151504160b98abc820701f42ab402f8e1e1c443a4853d005e109c04841018e22000a017c711026600bc279825681f7168c3a28113263e56fc9e640c59526296455f9869154501361c6804c813b027406240f789be3e1207ac6e704c9039638188da81a3140406840df8e56084a06dc57102dd03660a7858a8187110ca9b40bb8dea080202ec07500b90006000956a80d716ec21a4017802e0e9a025c0f70a19005e1d480058746012c03580030e2e0e8405f8017000a02744a498b723420c440d586550cba030a035c3a1009602fc00b8005057a0312025c04b000602ec1d08017000a076415a806b0ec25144aa2867301b2036c1ba881d16221c6c1f140db98122c246058c030c4e4c2a06ccc1106ea2c6205dc3a128560b5486186e480d702ec025c3a1002e0014550804b018a00141d0801714aa2a7c1be868514fa526ca158171091a1a8c932404b84b20014548800515421c6c1d087611536005c15a8a5526421a54a91862724e21afc035804a818b2a4454f837714a9030e1d08761049647dc15986e481770e8400b8005013b02741bc98fa813b2c241c08c0e81174af480940498ade13bcc778427099a06da018c0bb06f214aa002c0db0116012400183a1074600149668899239e567c0619534800b0e8400b804902c6036c03680d9018a076404583a30382001406f821101ca02748f7803101ea491c102859b11f61e244f68dbd0b510276c7280c5011603ec024816300060e841d187490ec2130ca28833b23ee143c27f865b2a6a12c404e40f58352005c0189247040a23e445297a3039a1684077c4ef0ade0fd46e640e581b60e8c1d08049011603ec0b180d9018a01b400280df0542005c16182b5037e567c2b780e500621a549c988e1028236242c998ef13ba63fa072c0490116567c277810b31ca031407d816300060e841d187490ec2130ca28833b0a1e196c04e40df810606a4055d103063e42ca002c0171c0a40140c7913f1d6a001415180aa81b71b941d0808b03b2000c1d1847b01b2031486180db12925144aa2833b0caa196c736808306c20a5c29f820500dd036e1d1808b0092000c1d0825308f6036400b80832b3e2264018820505760e5403b8507227d036604580fb00060e8406bd42b05aa0f3a062c1a503420e8c04dd3992281022e02483a10746022c00b809b018a0684c70808331ca4fc405640c581360e8400b808b0092058c98780ac8187475404140adb33a27b43c8409b8092022c1d083a304b2026c3b08749002e058c07d82b52b5204cc041870f2ab254f40168111048a3d3c33985070a1e089c38c85e10c1e10cc25a84671f75026e1d183a10092022c07d8163015a09643b08749002e130ca2895450a1e13fc32a865b0cba51fc097809d0106069c15986e50136092c12990711d6a44b49359142813b09147a791f71a1e0c44a9a809d03d64ed401083f1050102b63b081a131c2069404191f7062201ac8a0408ba59a01240b183a107462264acf8083048a089c70e91d5005a32b2041c2730a65012604183a10746005c024808b04e60684056818d1fe20c7c7fb40ad87460124045827303420e8400b915b015a02fc94b845504b23e1205fd40b034a51aa056c3a3074201248ad808b002e) (ReplayFast.packedGroup 6 0x2d4201dc6b1032100a601d8029002d00c65888205164100a603083350076005444c802d000a074c0ea804100061c5c1a1813b0052011c01881690552153c0ae809d3322081402b95a1241a1ccc1fa805d012e040a02bc2110442078c0e6889b2e924edc5304031802a00c40528b4a808f00ec016949b0666123c90081a50dda0fbc33793250aa500c644c803107d61d841ba8b7115ee2cc450140298082000c1a180610076005444c800503aa015cb3b947f0052551402382a9169600c2023c16504450106030803b002a001400588990a4200b40e981d5007a01046c6827900f6069403e967728fe01fc02390711f463b9c7f68629052203740b387ca808f47dc02396e10c623df203ec27d269e39acb23804705c21b74730407b801609f401e91d31c9a4d3c75a829103c6123403e95a080c300ec00a80050016226401681d303aa49cc0d5806100f63e348e992bf008209f475a8e79069a01cc55840618356075409d800303a60184126802d000a474c44d804180e6299201dc03b035606940ec8041073e00b400280a105ae026c00580b3050e02e405dc03f0b1502e689f901121fe3f7c78c810701ba0dca059c005014a00f2055d13f05223c62052c0ef0451028603d803b035606942cd81d9008203b4016800503a60754b42803d25be00f4121800b113214840b9847d1ec64bb4b1480a102d2153c10f80f50be2578ca33917b097e3ada050c48d056e0a4452c803f1e31026e020803b0b360db41c3889926ba05cc062403b83b200b4020803b070e03b444c800d0aa6026c1f983f5084a108420f8eb72706578c1db409b83aa074c00281d9005a01041cf803b001a22641c3866923a601840058f79049e4e4a01dc005073e00b40208899001614847f091412206026c0a5803b154204f417087c1105a2a7c1c68a55069202941cb4041805a07640228fe1000a002c00181d9008a0b841cf91030a42450401dc32102961fb2016c03b034e001401682a9014206840d481d5026e1234001871729360fac0208017113202ac9b18b3101720dd48358309031502ae0188014808306840d38005005a0aa40d480a1026e1234001949b00760e7c1c588990a5602ac4f68b748077069c002802d055202840d081a903a6075409b848d0286009cacf80b310d500b60d381a903b200140e98041073e056c38b803b2b3e050c05d802d062a090ca58920b23aa082416b8b430c620f6433780bd29a500ee02081a103520e7c05081a703b20014005815f1e36404c881907f05220374727823d00761e9c006917f0e7a34cc8c3885d22d1057e0d381a9000a090ca5891d500fa0b5a0adc1a900820e7c09395a902b64754add415b800a069c0d481a1014201041cf81d302b656a40b7800b0006075410f8b43118a51549fa8f7902bd05be0938003296205bc246415ba6ee4fbca1c815a82df05bc148877082df3bec76682ef1dc505a6330985e808306a40208169008202840d081a9000a07540b78223048e005a0b7d4b1259264bc8cd4169a7de503c00b40418082005a03ecb430cda01f20b2d2c927ea4f5a0afcfa714c901f62a786ab041a1ccc1fa809700ba01f42a84041834e00140d481a103aa01040af8b43002a4fd4045415fab424b2495f4041802e069c0d081a9000a074c9bb92970552153c123815d008201cccc8415da8a20d1a0add0eb0285034635880d082af0dd400a414d8b1a0ff41e0840a828f0654827413b868a0d0c03041378cc63bac1468ef2826b19bc138826f050102b631385f680e71da4039816903b2001409a839f066a0d1cc388619049a091c08b8705000a5564005868d2a6251fc2718857015a115452a4135873e1d8400594512a8a5034334947f11360adc8fb9531091902b623e861b141901ce002839f001600540568073049a0d0c0908057269e27b453140ad82d20d1c1cf8015000a1da4056949b28564fc40d1848d1c1e2d2a094c173157d00f615482c0807300dc01c803d1cc213240948135007200ec01e8f51006e39842648ddd0bda58a209ac037007200f473084c92ec204a62398f8a807b04a401d803d02560c2483a8309026904a6095803b007a04a483a81358a1e41f2095c00301d904a61868016821f13bc08741278006045a07cce6105de3a3204bc26d012e0a9c15740e5957e0e4c55940df877a145a05ec2c90966136202fc1011a9a000c38b898100be168c91080ca80bf000c38b851d09e6260428b805f000a000c170816b017a11e48b68523073e050c8f640bda8fe5ba448f408780b21732029c0bd00a603b4043935d024e298a029c08714ca1d2c01f84410d5a037c34583dd00a63db206fc087017a039406f8a6281cb021c15e8a6481bf298491e88e9110603b453289f301bd02f6043828b14c9021e01f935d14c63e1c043921b0c3646b41ee86950e36608438088f911ee225c44186bd0e7e4f7425a855d09e64dfc23c851700ca0bd41018132810f29849ae8a630e0e4d244ae405381f211fa01fc053007e02f404380e514ca160c0768701287a23ac452942b091a2a8418e8ad512ea2b9c98a861b243665e2029c0bd0692021c31a80e500a650ac1ad949b02e20622043c03f010e039408b8a6513a616240cd88e91106201c0948ae30ede2a82094d21b0c365c6c550408781ca045c384803f0b0603b409491ab11d6)))) (q (q (ReplayFast.packedGroup 6 0x5fe057817f1545067e063807518a6058e380951d3072561a057cc47154601d462980c7015e031c1c08b1a8227139c90e887b247e0aaca4c896f05d101d60638701304a19dc62388992a3e0c1200dc01b00ea058c0ed857680e712bc039803d863a041a00dc1131f22141cb3181ab000a00f400d932282270014089419781360304b8380ee8227141c0cb81130b46000c00b813b00c210b499141138032032c08985b72815065e28396e9032e00b4001800503dd066e0229182832f0c1c00141958b06168c06581d9015100ee4ee803a83231a5cab940df8496081cc9780de831f0c1c860813a809b55fc05c402f805e01320c6c02f3339062e0179990813b00bc04e4049805e0122082c02f0209007e017801e831300bc3c8417f805e0c6a090c02f024103de01780f682fb00bc2fa416f805e3b92065c02f019505a6017832682cf00bc1ae4165805e3e1a06cc02f01b1057e0178d7e82bb00bc620415b805e30ba0abc02f174105560178c5a829b00bc654414b805e319209ec02f14c504e60178a9e826f00bc569412d805e2aba094c02f15c904960178ac8823b00bc55e4107805e2ba2081c02f184904060178bb681f700bc66740f5805e31ea077c02f16b5037e017838c81bb00bc5f740c7805e3142062c02f168d03060178b26817b00bc57040bb805e31ca05cc02f0b1502ce21780c68163091cb4140a9805e162c2b68058803705ac00d40a5a876000a04dc02f01422c4404d80a9161a133c58580a5163207fc58b40a9805e2c5c05299671631026e01780a51632026c58793eb162d026e0178b17168200bc0528b19015202845888b170cee497c586814d162a1c8c57594751662026c52a40a9805e2c5c0528b190cee0284588894b129e02c4587925f161a1ac4054858d00a22c52058c02f162e02c447a87872a2e51b457c942b013902c6052981b163102a61eb926f07fa163405440a581420a2c58840a1814200bc58c89ed162d0286c128b0d005e2c5c05287010141029625f87ef2f7d0286a8e88eb112e216433b84bf26fa2344bd4409b899600bc58b8a550006526c0b88017066a1c04a8e88e911c6220c945918b2f423accc108b15161e4fb458c403b82e62aca017c02f0075025e2d0894c8113014c52c408582c214d2040c735004101fe09d801680d7139c38f85d1115e25ba023c3b3257500be017858508b238b2017c70f0b0e01ac9b78459005e037c28c402f88b201acca7832f005e16e402340338cee1d44476878911d6225c25f80332e7a2e042d5823f083a1584c49407da86e0dc419983432686585a03dc713280d01be33b84a6808f4ee4023935d0e1e651c07d905c805f11642c285c30b8e058c0174057a856015c04e406182da1b1a02ec03b017501061e9828e807700ec001804680770964020838b008e465c01d820500c201bc02e8b0a80df0104411804680c3010401d838b232e1a54020876923e608142f9804680770e2c8cb804100c2312c6818c090cf210e4277803b00de315c05880410d2a1da444b90e91a421e9201dc0410b361c6c00081cd0c42494401d83ea80c301041c59197008e0184c108599180601f4623811100f501f6277838b232e011c020807d039a166c000407db04223e444b88a50b321a5431088c12f2e609c10883e107d62c6c33d90270d7a0ad425a80d303c90186020838b232e01842af981b0b3263d403dc76118990186020882305bd01761ba8b553041011e9ae8259008d015e1c5942b232e011e0208263008e015c076804108721a5409c4057a6de011e0aa804100ae03b434a80470c4e552c45c918b1649011e0208259008d015e2c2845903b216542e340479556081454d404180ae011c020808900c21a2490b80ed00f61ac402e80850e1e19e43a48907095e13bc4d0859b15ce08ac0c8407b808e015c532848d056e1a6402e8117010a2ac4020988711764694173954880c3021402380571562017408b8a6515c644f4166836f09ee202202ec38b0ec2653c02b804701da02140208ae31562022448384af14ca19e4262843904be123412e85750d26085c5734047808e017402b808518de01840208b5108a203043498697198e33740928cb280c3017402b808500c231bc260811280c3053c080405d80c20104262867900ae02145948439120e2d2427780030716514458c83db0caa1c8402e825f167e2bdc2cd800103222d62030c0410202168c02b844d010a029c001838b2b96005403d8375337a31d431398c71d95015e020844d18b20af42e280610716572cc1292cd09b2020402b80a700f71134262811d2e863b0202bc4c5226a45ea023c585020101060428041008e0af4001838b2b9655141ed8c4d02ae0af2023c04126ba3274ae5935d0e9e000c1ac4041810a01040238c53010a55142034047a6ba0184ca78b1b28a219cc02384a126e6311c096806f07d61a5c12d8574808f4d74030994f18960c1444e9825188d0106023935d057a0184a288655329e01041828057011d018600182bc808f1d3c9ae83590006653c3a7935d06b205dc64c805d190e015c023830480af57249d289f2808f19d42778c1d0e42011c2ae859b00ad0176c45960f0bdd015e3908927193e60cc01d8b8e808f148450f956730ce4d8446e8c87114a166c2028001193d01062ce8774806b00d409440318062) (q (ReplayFast.packedGroup 6 0x14004918300ba5b74acf894c801301b400281bb004e058475c80092001009e00081432b3e009c08a800503760004034924f28ce4d540394069a68655f40344073a6b6014a036c001011d002606993e280030014004800100da04fc0dc406d80120e74006805f02ce13bc002800103760ad41b680ed2a16025443783df1bc61cf403680d32ac661b465e405f870a04aa004c06923060e74002800900ba06eca8583df26b6141c186886f1d7227ec39e840080135b7400280090a0e253402e4009873a00140008eb900ba000c06d81412725000600481ad00010026b6e8005037a03c4c9080ed00060e1406d8009001a04bca4b85530136554a000c00500be0e741b680ed011e000c38b9437001a059ca3688eb112e0ad419680310d0a00049c9861b07ee5e74659400189de000402491c519ba073461a839100ed017ea1c808e808f22649f1888e8037128c006801b008e014c251816b05625354ce086c70852017c01f84791aae45b4a59405f800a02e4991404780e6128ca6a84230076006c001842900be13e4061840902d61b1cce08e5f089a0754016800501d2002c0238441010201141d3408183f23904cb180cf0d520202023c5a11f1e3ea48bc915522d2290422280eb008d03a600b80450ef6474cc7640bb8d2a3c32039c4a329aa10a400d80fa8077076401d842d0052535201dc02902d6397c1588def001e0e7c04780bb00e600ec7c692532b32060413440bb82060e7ca6a842902d6397c1588def001e03a400180bb24a603d609a9200817753540018717002a023c2ae81c1021e0f6408980bb06ea065a05dc0f531ea02ea089c3790b52221c3c3923d13da31d2087c07506f205f2081c00f29aa023c2148e5f0562006c226803b01f702e402f403b82d637bc0398f8d034606940fc803a81d3095421882d681bb0ddc27d408981122972063c0cb1d2a2972062d2570f0e4a1490e40a5808a014e02984ae813755f49ad8119030500d6083867700a612bc050870114ca063412e809b271e123447588e911c6229444191c71542487c277983515ce085c5658035261a0fec01f8ae30e2a37ea051c1d90755014e0528052811309dc04440538142014c532825d031a041c051870101364e3c24688e3238e031430d913d1542463490d8171310600d2062c1070e024e3c474888311d6225c3f98521065209743428941127a0d5c3a085650ac62a8419c80c50f060afcc82863e818b041c380938f11c6471c4748521065209744a0893d05a2463427484e702f205ec16940a380a6028c052c0a5014203141bb8e94818b014c0c440a580a604f44f68a64814700f40764053814619dc14580ed259a029422698250e021c7c2af80530ea623a4441873f0c420d42052d8250a420a2c07684d92532157c0fd40a3b04a049414580ed259a04a408284bf08760294051953f0179029639484dc814304b438080a115461a0c0628ab10e361a54052957a817f15b415c40a1817e031c0508ab0818f02fc07680c7154a160c948828315560f144e540c7b2ce04b2062c0a1017f031405f80e8818b2a9405f8ab1025a044c25780bf156204b49f68024817f27b409640a1851603b2029c0a1022e02fc07680530e2e18d45528113021e12ba05fc053154a659c1458ab080a702941bb8052814b02fc0b980a500ea0ddc52c40bfb04a0294057c7012a3a35740c540a5820a60940c440a185c2048204fc1290c42028434a8139013e045c19b8d3e814304a43108705022e027e3b4813903124944c7b409b831a041c5588701271e238c8e38879154101a6001806880c7123402182cf0005010e1458731011e026c031872f008604e47ee8a9c8087026c03180a10996010c3979825002a0e040ae91cb0205026e2af804280d70eac0d18b4a80c7018c052806980ba460a031c06300d201140354079a49e4f8c2bb95ab2d4d01ae1c281170e120b2c0218719041e4dd48d5808880d31bbc021872f0e621bb49cd836306ca06bc00b8145017e0eac32e866f00f20944034805d2d4e5bdc6764069adba01a400a406380861cbc3778063304a01ac1b280630dde1cbc021982500d60d8c337865d002a005cacc87310dda069404d8145075646d403c82512dba027c034d00b00d20b1c06c850f2b19027e094848d0abe09d2035c385008a045c094812505961c14035409b80861cbc38c86ef273650ac02281170252049419b8705032101e6992807880c7010c398800f26bd010e02187310516023a021c0430e5e1cc4377806301362d1438086770c4219fc577939b28560db457f892d0ea5018e021872f0e621b7c0629485070223ac3f9889700c6027c5cf98590dfe2404782830503e23322031c043018a521447588970e5e1cc438c809f0c421a4c1bf8f05248a2e4418280af00c62e7204fc0c50dde168c04f939a818b1cbc3988ad10e622a5c02180c502ea1232062c7010e621bbc9cd942b06da4e3c54b810b11d20cdcbeb40438e62031406380dd0e0a05a4397873101f6056c38c86210d2619ecbb4974b14ce010c0ab40c78e62031439780fb02b650ac0ba815680eb01d460140afa47a524c47593612ae101d60bf8075033e073203ac0c70e0202bc03a8c5328b648cc182417f818e01d4629861b308605fc1ca83ea82ff01d462980c7015e067c0e68701042e0c140bf822f3035) (ReplayFast.packedGroup 6 0xe14137993300d600fa009d42b0013000c003c0090056001c4f68136800f001c4f68008800f00ac0298033000e0024076805d23061684c0d88fb0f12241c2af98f5237a047408480bc801300ac0298033000e03b401e8ad4800f00ac02980330012004c01580530086001c2ca803500120d0436786b70aba0e1408b839d06da0ad40b280330652123434c85a3069201948a0904f22063b240e5833d067e0cdc01b87d50fb6209c1cc846710ea11c2004c0350011010e01a80050013002c051836d001100d601580532856017a004c02b00a60594019848d00b2010a003c02b00a60764003838500120dc2003c02b03b205cc2d18117006a0db402f804b073a4f8c02b805501be01b4ad4953b03664d5403980711fd640a47a29019066e001a038c1cb1caa1f5c971807080e703e47524071ad52577476d406d83b20154015805302ca00cc0da806d00e5015e01593e3022e05cc2d1904f317e440cad4953b067e3e3c9aa80571d91017e0158053006a0db4019811703b20ca42d18349050e017c71e9141209e072c3ea882707360e5c34a876b00ca23dc2738a1280db00ac02981d90b4600cc0d9804b00260e7468780828097123401580530066002c1d582b700860db40638a64806b0024051402b806a00cc0258035006601b45508a650056045c07b8319066e0b2c014801515c611d405f811f00ba003403d4035805e226401a806d93da00ae44c802b01da041cc10809f11ee1ccc441818900ba00a402581170272009cb96971b024661c405e861b0aba1c4c9ea945b0a5e5a9a015c56d0055017e03681d900a609ac038836706da0dac373992f029e00cc683805f02ca03340d9807300ee5954c2580b105c901de1d682a1010501ce55097cf027101c60d2805480db50ac029405f829e014c135874d00aa0dacbd581b50dce1bbcad480852519016615b980114c9015602a814f0b4617340d7828b0ada01b40d8859500a6002cb6e8171002601640b9805f00e20e741c283bb0a164f4c79c90ff07ba391c2a392b52e02394c778850903ea4f1c430406d829e01542e681af1fbe15b40298349209a052415a85a3075a07443eb87af104a52d47c5806d06125944170907d002a09e41c14055829e06c401180730b2a05ccbab80ab00a901ce01185a304c216542c88171096a01c6194816508ce2b2c56a843b0d2e1564ac4403b8076005a037c4651d7101b68f398e10759019609b94e715a901660b9805880c71a4c310806e80c3038c0738e8480b711b405c4043891a0adc09e403f80b612340218029070a5664a4d93f101320074011848f09ea1c5c16a80b50cca494cc998ddf0066036c2b6819505f2324ca6c803f2df602cc10e81fc803b526c9f88099070a494c247959906e201949aa900b003a02e2021c033091a032c2d1949b27e202641c2848f008607040d281d52cee018c1e8806112f214bc25a83f90b56221c4428787231602ec5ca810080c7168c05c91828087526c9f88099070a494c247959906e24f8c032935501e2223c00e80d920150076337865d070a655c00e958d0a1e289a019c043239e00cc0314069818a4a22020c45d017100ce02188f300820a2c02187790006226413081270066002c000800880670adc4818a5d027a23fc52d8705006501961c280d680c313c4061405781c224a2025c029070a004c1b8404180860b3a015c1d90571007607f80412bbd0026009828b00ba012c929848f2b32004cc12828b003a019401580ff29a2002437d85c88057012c00e848f00560f44c6a9612803b012c929848f00260a2cc12810509b24a6488b9173003a0a1c94b9739016e06c4085837d1a39007614584d925321234899802b00865664167811700ae04cc038881301aa007202bd1171f0252047fc82f1041641da025c0131132014a01fc0910a2e13ac0994013807e005c0258251000a015c00982c7249e05b42bb807d30e100fe00b804b02da094410d8057091e00fc0098005017e54e47438f8d002a05c402f850b07a20f1c0828a27021603dc1be808880bf29bc23c805981ca0c12025c057091e00fc0098017000a0164076804b010d016627880050b465a9c8c1829901fe166c8f080c309b1015e01f801305ce44fa01fc013007e005a025c0ff244d00fe002922700e203c401f805d01520bfc4474013802e0014162801300ae017402c85730385004e0508015031a012c34a969d002605ba02bc48f24a64e6cb9c84f1273a1b9c94693890385012e00a80a1024206341a6834b118e015a023c061004f005c00083ac8013396cad54001801200040228047020e00240238001008a012c0348027198e130402f402786da1c04c9d88eb112e002401382b5085501a6290808f0012011c00080450079012e000859b008e0114004804b15aa00f402fc05f18dd012e000859b008a0d2402940478002011400482b506da1a54076804700a60ca40b2874d070a042c3b5846711f223d425a84bf098a4c1c3c39427013e049408e813d19ae1aa405e805d00965a5a023c6950b36539c09281053042044425f88f9017a225c740921a804f19dc33d80ee8013000444c9825000a0114004804300be473c02e8078801322640528001800a0004a1c93772cca62fc02393e301e262ea000c005000206e4b6e81bd230601740018385129a04341c440018002))) (q (ReplayFast.packedGroup 5 0x505c00a839f2205002600680090001003600081a303420064009800d000a00a48bc84bf054a006a009c0130001003600081a30342005c00689dd0aa6006e20d801a802f0004001801183aa01fa006c001073e00040d181a1000a002ca69885d0bc900060008003003a0114010859d304a005401f80b90042003c0158697013a1c84006800100061c5c02280170756004419a82b5061246b400f8703015900860068001008a00541d5818b013a00f415a869504fe27b410288f9003e030444b867b310e1b84a9f8074801b000c00e80188003000400e80028003003400c8001006e45da000c00d005e00fc05c844d08ca11b4156935b061a00c41838ec910de0f7c8098159030e40f480c82390376217c81f89f700c20004005400d805e006401f8047035a00340108eb922825b4c42f80f3033a010c76496eb0836009c09d84cd060a029c5984021801a011c049802f007e141c3a280b92ca601340138e4106860d1401080351132003a01ac03f006a57d423195c10ade517ccb1400d808e024c0178717007e4ddc06980c90076141c720874529e202e4281965303c20084024856f001a1ccc0c98185062d0126a858096807706b400c803f1d723904b69804110be136401d84e1089a119414f842f00160184827918722aa45a4224823f13ed011e3a294f1008e012c01f4047808e00fc00c80b9009253c40178eb91c82525cb69846b03063b2404c80d129a2009c45b839d028e0052023c03f003202e402494f10e8a011c027804b8a0e0134025803582a2003401a404d807e5b4c026404f807e006405c8049005e1c5c75c8e41292e11ac28286a9037a009c800854132b24ca2024c50300dd011e01f80b9005e1c5c02396d308d6013472094970a0a25340988027111e22640c780490d6501360a9803e808f53c43a280191d7200dc7208047001a0544025c08d0389011e0178717001e00d439a811a808760940ce403fa306010c01f804b1e92011a025c03f008a010c0018fe7021a142c3fb80f52245011e0218003007e0064b6e83708087066c805403fa0ba20640229772803712ac00d403d813a491c0c5403b88d6139201cc37506f2065a018c00d338500460e796a700220544b0d804c803317140b38701006231bc60480192b0e058ccb38de3039a085c62b403182ce0de438080150072011401d8de302ee00f461c82d1006100f6047837928da238c945988b040a464c4de86b1042e014461a403b86f2013ca36403181ba00c201bcf911d7100d600381510002011c933402b800e057c1c0837502a9006e62a814d183e22346554013803600ea004c0050026002416a949b27e2) (q (ReplayFast.packedGroup 4 0x401180010b46000c1a08005001e032a002c001017e000e0ec80018002000c004836d008a100c1cf937727de5994a1c8005096a5a1421094d1045200b4041841b00150016004804500020e7c0018403006600643bd865526ee50e4b3293ef000a00bc38b802d29a614c4c14841b0106056c60f837f1859002600480148017056c0318c2c8013000c01980190002070400493ef304a00a401584bf0016000c019801906f20092004c0030066006400081c10b3a609401584bf0012002e1f387ef029500260018033003212fc00081c10cee01a2001c0010382000c0048045034a0054a188019005202bc0c5809d007a081447d814b0f124fa2004c00900520002004c0010012598c04780110016062c01c89ed26be052a005c00d023e0004004800b011e05c425a81c103321f4c44885aa801b00040018009001606840d19663230602e42328011000a11ac38b851b06be019c3798513001a0e7c18a920b1d750036004800b001a0b6a008c0090002598c001918301721194a4b846b0082002c008813527e1004607e84210a5e12542c08010801b5b4c8c1400b8012002c02d91828017175c00c8009096a000c00081c10b5621ac0458887002a1e1c002830d28da65ac0cb400980060b840008009000a00b40ea800b23a645047f090130116) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41237 : (runProg 6 (evenMask 217) (s41237,get4 s41237 0) p41237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h56 h60 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s41237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R (R Z7366 u46 46) u95 95),(R u1 Z4 1)⟩,⟨Z894,Z4511,Z894,Z894⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨Z2639,(R (R Z6589 u47 47) u95 95),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3741,(R (R Z7566 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1098,(R Z4787 u78 78),Z1098,Z1098⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R u53 Z2760 53),(R Z6789 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,(R (R Z3978 u78 78) u86 86),(R Z7730 u47 47),Z387⟩,⟨Z1320,(R Z5081 u86 86),Z1320,Z1320⟩,⟨(R u106 Z2171 106),Z6010,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6995,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u79 Z639 79),Z4219,(R (R Z7848 u64 64) u128 128),(R u79 Z639 79)⟩,⟨Z1520,Z5230,Z1520,Z1520⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6302,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3319,(R Z7159 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7433 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z956,Z4600,Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z5457 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u60 (R u56 Z2671 56) 60),Z6666,(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩⟩,⟨⟨Z242,Z3786,(R (R (R Z7604 u64 64) u95 95) u128 128),Z242⟩,⟨Z1161,(R (R Z4812 u78 78) u91 91),Z1161,Z1161⟩,⟨Z2016,Z5707,Z2016,Z2016⟩,⟨(R u53 Z2820 53),(R Z6835 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z446,(R Z4008 u78 78),(R (R Z7763 u46 46) u47 47),Z446⟩,⟨Z1347,(R Z5108 u86 86),Z1347,Z1347⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7042,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u79 Z732 79),Z4291,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1646 96),Z5283,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2448 u109 109),Z6358,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3378,(R (R Z7201 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z7474,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z5501 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3830,(R Z7649 u47 47),Z304⟩,⟨(R Z1203 u32 32),(R Z4850 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u56 Z2040 56),Z5796,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 Z2882 56),(R (R Z6873 u64 64) u128 128),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4047 u78 78),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u79 Z532 79)⟩,⟨(R Z1415 u32 32),(R Z5158 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2225,(R Z6158 u47 47),Z2225,Z2225⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7078 u46 46),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z758,(R Z4346 u91 91),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5320 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6425,Z2498,Z2498⟩,⟨Z3428,(R (R Z7256 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,Z7516,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z4762 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,Z5553,Z1955,Z1955⟩,⟨(R u117 Z2743 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R Z7693 u46 46),(R u4 Z345 4)⟩,⟨Z1288,(R Z4892 u78 78),Z1288,Z1288⟩,⟨(R Z2081 u120 120),Z5855,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2931 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4166 u86 86),(R Z7824 u47 47),(R u68 Z581 68)⟩,⟨Z1481,Z5201,Z1481,Z1481⟩,⟨Z2249,Z6226,Z2249,Z2249⟩,⟨(R Z3206 u128 128),Z7123,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4404,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨Z2576,Z6509,Z2576,Z2576⟩,⟨Z3495,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R Z7385 u47 47),(R u1 Z9 1)⟩,⟨(R Z913 u86 86),Z4528,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1818,(R Z5424 u91 91),Z1818,Z1818⟩,⟨Z2648,(R Z6614 u46 46),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z192 1),Z3760,Z7576,(R u1 Z192 1)⟩,⟨Z1130,(R Z4793 u78 78),Z1130,Z1130⟩,⟨Z2000,Z5673,Z2000,Z2000⟩,⟨(R u117 Z2784 117),Z6796,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3984 u78 78),(R (R Z7737 u46 46) u95 95),(R u1 Z401 1)⟩,⟨Z1328,(R (R Z5088 u86 86) u91 91),Z1328,Z1328⟩,⟨(R u106 Z2176 106),(R (R Z6025 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2953 57),(R Z7007 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z655,Z4245,Z655,Z655⟩,⟨Z1533,Z5249,Z1533,Z1533⟩,⟨(R u106 Z2391 106),(R Z6314 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3337,(R (R Z7166 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R (R Z7443 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),Z4615,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5474 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u60 Z2680 60),(R Z6674 u46 46),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z249,Z3792,Z7621,Z249⟩,⟨(R Z1176 u95 95),(R Z4819 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2024,Z5723,Z2024,Z2024⟩,⟨(R u117 Z2844 117),(R Z6845 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4023 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1353,(R Z5114 u86 86),Z1353,Z1353⟩,⟨Z2204,(R (R Z6098 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u57 Z3013 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4310,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5296,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6378,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3386,Z7221,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4692,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z5523,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2728 53),Z6719,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3835,Z7662,(R u79 Z315 79)⟩,⟨Z1235,(R Z4857 u78 78),Z1235,Z1235⟩,⟨(R u56 Z2047 56),Z5802,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2914 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4126 u86 86),Z7803,(R u4 Z551 4)⟩,⟨Z1447,(R Z5164 u86 86),Z1447,Z1447⟩,⟨Z2232,Z6170,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7087,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4364 u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1734 u42 42),Z5329,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2504 u128 128),(R Z6458 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3445,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3722,Z7525,(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z5566,Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z6762,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R (R Z7702 u47 47) u95 95),(R u4 Z352 4)⟩,⟨Z1296,(R Z4903 u78 78),Z1296,Z1296⟩,⟨(R u57 Z2097 57),Z5954,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2935 121),Z6964,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4187 u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1498,(R Z5210 u91 91),Z1498,Z1498⟩,⟨(R u60 Z2261 60),Z6250,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3211,(R Z7133 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4418,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5372,Z1788,Z1788⟩,⟨Z2599,(R (R Z6529 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3505,(R Z7303 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z917,Z4536,Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z5430 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z6634,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z208 65),Z3764,(R Z7584 u46 46),(R u65 Z208 65)⟩,⟨Z1137,(R (R Z4799 u78 78) u91 91),Z1137,Z1137⟩,⟨Z2007,Z5679,Z2007,Z2007⟩,⟨Z2806,Z6812,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3992 u78 78) u91 91),(R (R Z7747 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1336,(R (R Z5095 u86 86) u91 91),Z1336,Z1336⟩,⟨(R u106 Z2181 106),Z6034,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2979 121),(R Z7023 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z663,Z4252,Z663,Z663⟩,⟨Z1566,Z5259,Z1566,Z1566⟩,⟨(R u79 Z2434 79),(R Z6334 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3352,(R (R Z7172 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R (R Z7452 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4650,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z5480 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2695,(R (R Z6686 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨Z254,Z3806,(R (R (R Z7629 u46 46) u64 64) u128 128),Z254⟩,⟨(R Z1180 u95 95),(R Z4825 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2028,Z5736,Z2028,Z2028⟩,⟨(R u117 Z2848 117),(R (R Z6853 u47 47) u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4028 u78 78),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u106 Z482 106)⟩,⟨Z1365,(R Z5132 u86 86),Z1365,Z1365⟩,⟨(R Z2214 u47 47),Z6110,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3037 121),Z7062,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4316 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,Z5302,Z1659,Z1659⟩,⟨Z2482,Z6394,Z2482,Z2482⟩,⟨Z3415,Z7232,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,Z3841,Z7676,Z323⟩,⟨(R u57 Z1248 57),(R Z4871 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2060,Z5810,Z2060,Z2060⟩,⟨(R u57 Z2920 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4132 u86 86) u91 91),(R (R Z7811 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1461,(R Z5177 u86 86),Z1461,Z1461⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7094 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4376,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1743 106),Z5338,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6486,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3456,(R (R Z7277 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1967,Z5572,Z1967,Z1967⟩,⟨(R u117 Z2752 117),Z6769,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R (R Z7711 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1305,(R Z5066 u86 86),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5970,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),Z6976,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,(R Z4196 u91 91),(R (R Z7836 u64 64) u128 128),Z599⟩,⟨Z1506,(R Z5216 u91 91),Z1506,Z1506⟩,⟨(R u106 Z2272 106),Z6270,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7139 u95 95),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z864,Z4478,Z864,Z864⟩,⟨Z1794,Z5389,Z1794,Z1794⟩,⟨Z2608,Z6540,Z2608,Z2608⟩,⟨Z3530,(R (R Z7331 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7410 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z940,Z4552,Z940,Z940⟩,⟨(R u4 Z1836 4),(R Z5449 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z3780,(R Z7593 u46 46),(R u65 Z218 65)⟩,⟨Z1153,(R (R Z4806 u78 78) u91 91),Z1153,Z1153⟩,⟨Z2011,Z5692,Z2011,Z2011⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6827,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4002 u78 78),Z7757,(R u65 Z430 65)⟩,⟨Z1340,(R (R Z5101 u86 86) u91 91),Z1340,Z1340⟩,⟨(R u106 Z2185 106),Z6050,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2999,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z675 u46 46),Z4270,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5267,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2444,(R (R Z6346 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3359,Z7189,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,Z7462,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4666,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5493 u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R Z2716 u124 124),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3826,Z7637,(R (R Z280 u78 78) u86 86)⟩,⟨(R u56 Z1189 56),(R Z4843 u78 78),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 Z2033 56),Z5742,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2875 56),(R (R Z6868 u64 64) u128 128),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4043 u78 78),(R (R Z7787 u46 46) u95 95),(R Z515 u15 15)⟩,⟨(R u60 Z1403 60),(R Z5141 u86 86),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2221,Z6142,Z2221,Z2221⟩,⟨(R u60 Z3066 60),Z7071,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4336 u91 91),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u65 Z1689 65),(R Z5313 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6406,Z2489,Z2489⟩,⟨Z3422,(R Z7244 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,Z7506,(R u4 Z152 4)⟩,⟨Z1023,(R (R Z4756 u78 78) u86 86),Z1023,Z1023⟩,⟨(R Z1949 u46 46),Z5537,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2739 117),Z6740,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3860,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z4884 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u120 120),Z5842,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2927 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4146 u86 86),(R Z7820 u47 47),(R u4 Z566 4)⟩,⟨(R Z1472 u61 61),(R Z5186 u86 86),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2240,Z6210,Z2240,Z2240⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7115 u47 47),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4396,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1750,Z5356,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6494,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R (R Z7282 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3735,(R (R Z7556 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1087,(R Z4782 u78 78),Z1087,Z1087⟩,⟨Z1972,Z5580,Z1972,Z1972⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z6778 u64 64) u128 128),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R (R Z7722 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1315,(R (R Z5073 u86 86) u91 91),Z1315,Z1315⟩,⟨(R u106 Z2163 106),Z5990,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),Z6986,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u45 Z618 45),Z4206,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u45 Z618 45)⟩,⟨Z1510,Z5224,Z1510,Z1510⟩,⟨(R u45 Z2313 45),Z6286,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7150,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z885,Z4494,Z885,Z885⟩,⟨Z1803,Z5403,Z1803,Z1803⟩,⟨Z2613,Z6562,Z2613,Z2613⟩,⟨Z3539,(R Z7358 u46 46),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z7368 u95 95),(R u1 Z5 1)⟩,⟨Z899,Z4518,Z899,Z899⟩,⟨Z1815,(R Z5419 u91 91),Z1815,Z1815⟩,⟨Z2645,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z180 1),Z3756,Z7567,(R u1 Z180 1)⟩,⟨Z1100,(R Z4788 u78 78),Z1100,Z1100⟩,⟨Z1977,Z5658,Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6791,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3979 u78 78) u86 86),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1322,(R Z5082 u86 86),Z1322,Z1322⟩,⟨(R u106 Z2173 106),(R Z6014 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6997 u46 46),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4226,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1521 u32 32),Z5233,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u106 Z2385 106),Z6306,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3323,(R Z7160 u47 47),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,Z7438,(R u65 Z25 65)⟩,⟨(R Z964 u91 91),Z4604,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5459 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2673 56),(R (R Z6669 u64 64) u128 128),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z243,Z3787,(R Z7608 u46 46),Z243⟩,⟨Z1162,(R Z4814 u78 78),Z1162,Z1162⟩,⟨Z2020,Z5718,Z2020,Z2020⟩,⟨(R u53 Z2821 53),Z6837,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z452,(R Z4014 u78 78),(R Z7764 u46 46),Z452⟩,⟨Z1349,(R Z5109 u86 86),Z1349,Z1349⟩,⟨Z2191,Z6078,Z2191,Z2191⟩,⟨(R u57 Z3010 57),Z7043,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4294,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1649 96),Z5284,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,Z6362,Z2454,Z2454⟩,⟨Z3382,(R (R Z7214 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,(R Z7475 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z5502 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3831,Z7650,(R Z306 u15 15)⟩,⟨(R u96 Z1213 96),(R Z4852 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u56 Z2042 56),Z5797,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z6877 u64 64) u128 128),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4048 u78 78),(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z543 u91 91)⟩,⟨(R u96 Z1431 96),(R Z5159 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2226,Z6162,Z2226,Z2226⟩,⟨(R (R u60 Z3075 60) u64 64),Z7080,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z771,(R Z4350 u91 91),Z771,Z771⟩,⟨Z1706,(R Z5325 u91 91),Z1706,Z1706⟩,⟨(R Z2501 u128 128),Z6426,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3430,(R Z7259 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3716,(R Z7518 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R (R Z4766 u78 78) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1959,Z5554,Z1959,Z1959⟩,⟨(R u117 Z2744 117),Z6751,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,Z7695,(R u4 Z346 4)⟩,⟨Z1289,(R Z4893 u78 78),Z1289,Z1289⟩,⟨(R Z2082 u120 120),Z5856,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2932 121),(R Z6956 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4182 u86 86),Z7825,(R u68 Z583 68)⟩,⟨(R Z1495 u95 95),Z5206,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u60 Z2250 60),(R (R Z6230 u64 64) u128 128),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3207 u128 128),Z7126,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4414,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5367,Z1771,Z1771⟩,⟨Z2581,Z6510,Z2581,Z2581⟩,⟨Z3498,(R (R Z7292 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z7386,(R u1 Z11 1)⟩,⟨Z914,Z4529,Z914,Z914⟩,⟨(R u4 Z1822 4),(R Z5425 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R (R Z6626 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z202 65),Z3761,(R (R Z7577 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1132,(R Z4794 u78 78),Z1132,Z1132⟩,⟨(R Z2001 u47 47),Z5674,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2785 117),Z6798,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3986 u78 78),(R (R Z7738 u47 47) u95 95),(R u65 Z415 65)⟩,⟨Z1329,(R (R Z5090 u86 86) u91 91),Z1329,Z1329⟩,⟨(R u106 Z2177 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z657,Z4246,Z657,Z657⟩,⟨(R u96 Z1539 96),Z5251,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6322,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3339,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,Z7447,(R u65 Z30 65)⟩,⟨(R Z969 u91 91),Z4616,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5475 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u60 Z2681 60),(R Z6678 u47 47),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z250,Z3801,(R (R Z7622 u64 64) u128 128),Z250⟩,⟨(R Z1177 u95 95),(R Z4820 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2025,Z5724,Z2025,Z2025⟩,⟨(R u117 Z2845 117),Z6846,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4025 u78 78),(R (R Z7768 u64 64) u128 128),(R Z465 u42 42)⟩,⟨Z1358,(R Z5127 u86 86),Z1358,Z1358⟩,⟨(R Z2210 u47 47),(R (R Z6100 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3014 57),Z7053,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4311,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5297,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6382,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R Z7223 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R Z7484 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4702,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u109 109),Z5525,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2729 53),Z6725,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3837,(R (R Z7666 u64 64) u128 128),(R u79 Z316 79)⟩,⟨(R u57 Z1239 57),(R Z4858 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,Z5805,Z2052,Z2052⟩,⟨(R u57 Z2916 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4129 u86 86) u91 91),Z7806,(R u4 Z554 4)⟩,⟨Z1449,(R Z5172 u86 86),Z1449,Z1449⟩,⟨Z2233,Z6174,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7089,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4366 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1735,Z5331,Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z6466,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3446,(R Z7268 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,(R Z7528 u47 47),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4770 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,Z5567,Z1964,Z1964⟩,⟨(R u117 Z2749 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R Z7703 u95 95),(R u4 Z353 4)⟩,⟨Z1299,(R (R Z5058 u86 86) u91 91),Z1299,Z1299⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5958,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2936 121),(R Z6968 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4188 u86 86),(R (R Z7832 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R Z1499 u95 95),(R Z5211 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2264 u42 42),Z6254,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7134 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4420,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5383,Z1789,Z1789⟩,⟨Z2601,(R (R Z6530 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3524,(R (R Z7306 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z926,Z4546,Z926,Z926⟩,⟨(R u4 Z1831 4),(R Z5445 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,(R Z6642 u47 47),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z212 65),Z3775,Z7586,(R u65 Z212 65)⟩,⟨Z1146,(R (R Z4801 u78 78) u91 91),Z1146,Z1146⟩,⟨Z2008,Z5687,Z2008,Z2008⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6816,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3993 u78 78),(R Z7750 u46 46),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5096 u86 86) u91 91),Z1337,Z1337⟩,⟨(R u106 Z2182 106),Z6038,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z664,(R Z4254 u91 91),Z664,Z664⟩,⟨Z1568,Z5261,Z1568,Z1568⟩,⟨Z2435,(R Z6338 u47 47),Z2435,Z2435⟩,⟨Z3353,Z7175,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7455 u95 95),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4652,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R Z5488 u91 91),Z1865,Z1865⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z6688 u64 64) u128 128),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3808,(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1181 u95 95),(R Z4838 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2029,Z5737,Z2029,Z2029⟩,⟨(R Z2857 u120 120),(R Z6854 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4032 u78 78),(R (R Z7783 u46 46) u95 95),(R Z487 u78 78)⟩,⟨Z1367,(R Z5136 u86 86),Z1367,Z1367⟩,⟨(R Z2215 u47 47),Z6114,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3039 121),(R Z7064 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4322 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,(R (R Z6398 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3417,(R (R Z7237 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,Z7499,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4752 u78 78) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R (R u53 Z2736 53) u61 61),Z6734,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z327 79),Z3854,(R (R Z7677 u64 64) u128 128),(R u79 Z327 79)⟩,⟨(R u57 Z1250 57),(R Z4874 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2061,Z5816,Z2061,Z2061⟩,⟨(R u57 Z2921 57),Z6904,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4134 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R Z1469 u61 61),(R Z5178 u86 86),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2237,Z6186,Z2237,Z2237⟩,⟨(R (R Z3180 u61 61) u64 64),Z7105,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4378,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1744,Z5339,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6489 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3458,Z7278,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3730,(R Z7542 u46 46),(R u68 Z169 68)⟩,⟨(R Z1070 u86 86),(R Z4777 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1968,Z5575,Z1968,Z1968⟩,⟨Z2753,Z6773,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R (R Z7717 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1310,(R Z5067 u86 86),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5974,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6979 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u45 Z606 45),Z4197,(R (R Z7837 u46 46) u47 47),(R u45 Z606 45)⟩,⟨Z1507,(R Z5220 u91 91),Z1507,Z1507⟩,⟨(R u106 Z2279 106),Z6274,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3254,(R (R Z7142 u47 47) u95 95),Z3254,Z3254⟩⟩,⟨⟨Z875,Z4486,Z875,Z875⟩,⟨Z1796,Z5398,Z1796,Z1796⟩,⟨Z2609,Z6542,Z2609,Z2609⟩,⟨Z3531,(R (R Z7342 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7414 u95 95),(R u65 Z21 65)⟩,⟨Z941,Z4594,Z941,Z941⟩,⟨(R u4 Z1837 4),(R Z5452 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R Z6657 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z219 65),Z3782,Z7595,(R u65 Z219 65)⟩,⟨Z1155,(R (R Z4807 u78 78) u91 91),Z1155,Z1155⟩,⟨Z2012,Z5693,Z2012,Z2012⟩,⟨(R u53 Z2817 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4003 u78 78),(R (R Z7758 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1343,(R Z5103 u86 86),Z1343,Z1343⟩,⟨(R u106 Z2186 106),Z6054,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z676 u46 46),Z4278,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5278,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u79 Z2445 79),(R (R Z6348 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,Z7463,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z4668,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5494 u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6702 u47 47),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z3827,(R Z7640 u47 47),Z281⟩,⟨(R u56 Z1192 56),(R Z4844 u78 78),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2035,Z5745,Z2035,Z2035⟩,⟨(R u56 Z2878 56),(R Z6870 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z517,(R Z4044 u78 78),(R (R (R Z7790 u64 64) u95 95) u128 128),Z517⟩,⟨(R u60 Z1404 60),(R Z5142 u86 86),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨(R u60 Z3068 60),Z7072,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4342 u91 91),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u65 Z1692 65),(R Z5315 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6412,Z2491,Z2491⟩,⟨Z3424,(R (R Z7247 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3686,(R Z7509 u47 47),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R Z4757 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1950 u46 46),Z5540,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),Z6742,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3861,(R (R Z7687 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z4887 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z5845,Z2078,Z2078⟩,⟨(R u57 Z2928 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4148 u86 86),Z7821,(R u68 Z574 68)⟩,⟨(R Z1473 u61 61),(R Z5192 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2241,Z6214,Z2241,Z2241⟩,⟨Z3203,Z7116,Z3203,Z3203⟩⟩,⟨⟨(R u96 Z804 96),Z4398,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1752 106),Z5357,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6496,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R (R Z7286 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3737,(R Z7562 u46 46),(R u68 Z173 68)⟩,⟨Z1088,(R Z4783 u78 78),Z1088,Z1088⟩,⟨Z1973,Z5586,Z1973,Z1973⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6781,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R (R Z7726 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1316,(R Z5074 u86 86),Z1316,Z1316⟩,⟨(R u106 Z2164 106),Z5992,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),(R Z6989 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u45 Z619 45),Z4210,(R (R Z7842 u64 64) u128 128),(R u45 Z619 45)⟩,⟨Z1517,Z5226,Z1517,Z1517⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z6290 u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨Z1805,Z5406,Z1805,Z1805⟩,⟨Z2623,(R (R Z6565 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3540,(R Z7359 u47 47),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u1 Z7 1)⟩,⟨Z905,Z4520,Z905,Z905⟩,⟨Z1816,(R Z5420 u91 91),Z1816,Z1816⟩,⟨Z2646,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z181 1),Z3758,Z7572,(R u1 Z181 1)⟩,⟨Z1101,(R Z4790 u78 78),Z1101,Z1101⟩,⟨Z1984,Z5661,Z1984,Z1984⟩,⟨(R u53 Z2762 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3980 u78 78) u86 86),(R (R Z7732 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1325,(R Z5086 u86 86),Z1325,Z1325⟩,⟨(R u106 Z2174 106),(R Z6018 u47 47),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6999,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z653,Z4230,(R (R (R Z7851 u46 46) u64 64) u128 128),Z653⟩,⟨(R u96 Z1527 96),Z5234,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2386 106),Z6310,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3325,Z7161,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3599,Z7439,(R u65 Z26 65)⟩,⟨Z966,Z4613,Z966,Z966⟩,⟨(R u68 Z1854 68),(R Z5462 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u60 Z2675 60),(R (R Z6670 u64 64) u128 128),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z244,Z3789,(R (R Z7617 u64 64) u128 128),Z244⟩,⟨Z1165,(R Z4815 u78 78),Z1165,Z1165⟩,⟨Z2021,Z5719,Z2021,Z2021⟩,⟨(R u53 Z2822 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,(R Z4016 u78 78),(R (R (R Z7765 u46 46) u64 64) u128 128),Z461⟩,⟨Z1351,(R Z5110 u86 86),Z1351,Z1351⟩,⟨Z2197,Z6082,Z2197,Z2197⟩,⟨(R u57 Z3011 57),Z7048,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4306,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5292,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2472,Z6370,Z2472,Z2472⟩,⟨Z3384,Z7217,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,Z7477,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z5508 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3832,(R (R Z7651 u64 64) u128 128),(R Z307 u15 15)⟩,⟨(R u96 Z1216 96),(R Z4853 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u56 Z2044 56),Z5800,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z6879 u46 46),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z546,(R Z4122 u86 86),Z7798,Z546⟩,⟨(R u96 Z1432 96),(R Z5160 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2228,(R (R Z6166 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u60 Z3076 60),(R (R Z7081 u64 64) u128 128),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z773,(R Z4352 u91 91),Z773,Z773⟩,⟨Z1712,(R Z5326 u91 91),Z1712,Z1712⟩,⟨Z2502,Z6442,Z2502,Z2502⟩,⟨Z3441,(R Z7260 u95 95),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3718,Z7520,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R (R Z4767 u78 78) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,Z5557,Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R Z6755 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R (R Z7696 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1290,(R Z4896 u78 78),Z1290,Z1290⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6957,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4185 u86 86),(R (R Z7827 u46 46) u47 47),(R u68 Z586 68)⟩,⟨(R Z1496 u95 95),Z5207,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u60 Z2252 60),(R (R Z6232 u64 64) u128 128),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3208 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4416,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5368,Z1782,Z1782⟩,⟨Z2582,Z6514,Z2582,Z2582⟩,⟨Z3501,Z7297,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R (R Z7387 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z4530,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1825 4),(R Z5426 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2657,(R (R Z6628 u64 64) u128 128),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z206 65),Z3762,Z7578,(R u65 Z206 65)⟩,⟨Z1134,(R Z4797 u78 78),Z1134,Z1134⟩,⟨(R Z2003 u47 47),Z5675,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2787 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3988 u78 78),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u65 Z418 65)⟩,⟨Z1331,(R (R Z5091 u86 86) u91 91),Z1331,Z1331⟩,⟨(R u106 Z2178 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2977 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z658,Z4248,Z658,Z658⟩,⟨(R (R Z1551 u78 78) u86 86),Z5252,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2432,Z6326,Z2432,Z2432⟩,⟨Z3341,(R Z7170 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R Z7449 u46 46),(R u65 Z31 65)⟩,⟨Z970,Z4620,Z970,Z970⟩,⟨(R u68 Z1862 68),(R Z5476 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u60 (R u56 Z2683 56) 60),Z6682,(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩⟩,⟨⟨Z251,Z3803,(R (R Z7626 u64 64) u128 128),Z251⟩,⟨Z1178,(R Z4821 u78 78),Z1178,Z1178⟩,⟨Z2026,Z5732,Z2026,Z2026⟩,⟨(R u117 Z2846 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4026 u78 78),(R (R (R Z7775 u64 64) u95 95) u128 128),(R Z466 u42 42)⟩,⟨Z1363,(R Z5129 u86 86),Z1363,Z1363⟩,⟨(R Z2212 u47 47),Z6102,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3015 57),Z7056,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4312,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5298,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6386 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R (R Z7226 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3672,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4730,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z5526,Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3839,(R (R Z7672 u64 64) u128 128),(R u79 Z321 79)⟩,⟨(R u57 Z1242 57),(R Z4869 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2057,Z5806,Z2057,Z2057⟩,⟨(R u57 Z2917 57),(R Z6898 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4130 u86 86) u91 91),(R (R Z7807 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1450,(R Z5173 u86 86),Z1450,Z1450⟩,⟨Z2234,Z6178,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4368 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1736 u42 42),Z5333,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2506 u128 128),Z6470,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3451,(R (R Z7271 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,(R (R Z7530 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4772 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z5570,Z1965,Z1965⟩,⟨(R u117 Z2750 117),Z6764,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 Z361 68)⟩,⟨Z1300,(R Z5059 u86 86),Z1300,Z1300⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5962,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2937 121),Z6969,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,(R Z7834 u47 47),(R u68 Z592 68)⟩,⟨Z1500,(R Z5213 u91 91),Z1500,Z1500⟩,⟨(R u106 Z2269 106),Z6256,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7135,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4470,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z5385,Z1790,Z1790⟩,⟨Z2602,(R (R Z6532 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3527,(R (R Z7319 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R (R Z7397 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z935,Z4548,Z935,Z935⟩,⟨(R u4 Z1833 4),(R Z5447 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,Z6646,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z213 65),Z3776,(R (R Z7587 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z4802 u78 78) u91 91),Z1151,Z1151⟩,⟨Z2009,Z5688,Z2009,Z2009⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6818,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3994 u78 78),(R (R Z7753 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5097 u86 86) u91 91),Z1338,Z1338⟩,⟨(R u106 Z2183 106),Z6042,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2981 121),(R Z7028 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,Z4258,Z666,Z666⟩,⟨Z1571,Z5263,Z1571,Z1571⟩,⟨(R u79 Z2436 79),Z6342,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3355,(R Z7179 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7459 u95 95),Z35⟩,⟨(R u4 Z980 4),Z4654,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5489 u91 91),Z1871,Z1871⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6694 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3809,(R (R Z7632 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1182,(R Z4840 u78 78),Z1182,Z1182⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u56 Z2869 56),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z493,(R Z4041 u78 78),(R Z7785 u95 95),Z493⟩,⟨Z1394,(R Z5137 u86 86),Z1394,Z1394⟩,⟨Z2216,Z6126,Z2216,Z2216⟩,⟨(R (R Z3050 u91 91) u124 124),Z7066,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4327 u91 91),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u1 Z1668 1),Z5306,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2485,(R (R Z6400 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3418,Z7238,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),Z5533,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),Z6736,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3858,(R (R Z7681 u64 64) u128 128),Z330⟩,⟨(R u121 Z1268 121),(R Z4875 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2065,Z5838,Z2065,Z2065⟩,⟨(R u57 Z2922 57),Z6910,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4136 u86 86),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1470 u61 61),(R Z5181 u86 86),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2238,Z6190,Z2238,Z2238⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7106 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4380,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u106 Z1746 106),Z5352,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6490 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,(R Z7280 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3732,(R (R Z7545 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1079,(R Z4778 u78 78),Z1079,Z1079⟩,⟨Z1970,Z5576,Z1970,Z1970⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6775 u46 46),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R Z7719 u46 46),(R u68 Z371 68)⟩,⟨Z1311,(R Z5071 u86 86),Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6980,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u45 Z608 45),Z4198,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u45 Z608 45)⟩,⟨Z1508,(R Z5221 u91 91),Z1508,Z1508⟩,⟨(R u106 Z2281 106),(R Z6278 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3258 u128 128),(R Z7143 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z877,Z4489,Z877,Z877⟩,⟨Z1799,Z5401,Z1799,Z1799⟩,⟨Z2610,Z6546,Z2610,Z2610⟩,⟨Z3533,(R Z7349 u46 46),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R Z7422 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z942,Z4596,Z942,Z942⟩,⟨(R u4 Z1838 4),(R Z5453 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 Z2667 56),(R Z6658 u46 46),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z225,Z3783,(R (R Z7596 u64 64) u128 128),Z225⟩,⟨Z1156,(R (R Z4808 u78 78) u91 91),Z1156,Z1156⟩,⟨Z2013,Z5697,Z2013,Z2013⟩,⟨(R u53 Z2818 53),Z6833,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,(R Z4004 u78 78),(R Z7759 u46 46),Z436⟩,⟨Z1344,(R Z5104 u86 86),Z1344,Z1344⟩,⟨(R u106 Z2187 106),Z6058,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7036 u64 64) u128 128),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z677 u46 46),Z4286,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1643 96),Z5279,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2446 79),Z6350,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3375,(R Z7193 u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4670,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5497 u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R (R Z6705 u47 47) u64 64) u128 128),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3828,Z7641,(R Z302 u15 15)⟩,⟨(R u56 Z1195 56),(R Z4847 u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2036 56),Z5746,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z6871 u47 47),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4045 u78 78),(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z518 u15 15)⟩,⟨(R u60 Z1409 60),(R Z5146 u86 86),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2223,Z6150,Z2223,Z2223⟩,⟨(R u60 Z3072 60),Z7076,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4343 u91 91),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u65 Z1694 65),(R Z5316 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,Z6418,Z2493,Z2493⟩,⟨Z3425,(R Z7248 u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,Z7510,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R Z4759 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z5541,Z1952,Z1952⟩,⟨(R u117 Z2741 117),(R Z6744 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3862,(R Z7688 u95 95),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z4888 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),Z5846,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6934,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4154 u86 86),(R (R Z7822 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1478,Z5194,Z1478,Z1478⟩,⟨Z2242,(R Z6218 u46 46),Z2242,Z2242⟩,⟨Z3204,(R (R Z7117 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z811,Z4400,Z811,Z811⟩,⟨(R u106 Z1755 106),Z5362,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R (R Z7287 u46 46) u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3738,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1090,(R (R Z4784 u78 78) u91 91),Z1090,Z1090⟩,⟨Z1974,Z5654,Z1974,Z1974⟩,⟨(R u53 Z2758 53),Z6783,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R Z7728 u46 46),(R u68 Z378 68)⟩,⟨Z1317,(R Z5077 u86 86),Z1317,Z1317⟩,⟨(R u106 Z2166 106),Z6002,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2945 121),Z6990,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4212,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z620 u15 15)⟩,⟨Z1518,Z5228,Z1518,Z1518⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6292 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3263 u95 95),Z7156,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z888,Z4509,Z888,Z888⟩,⟨Z1808,Z5407,Z1808,Z1808⟩,⟨Z2634,(R (R Z6566 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3543,Z7360,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7384 u46 46),(R u1 Z8 1)⟩,⟨(R Z911 u86 86),Z4526,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1817,(R Z5422 u91 91),Z1817,Z1817⟩,⟨Z2647,Z6602,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z186 1),Z3759,(R Z7575 u47 47),(R u1 Z186 1)⟩,⟨Z1129,(R Z4792 u78 78),Z1129,Z1129⟩,⟨(R Z1998 u47 47),Z5662,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2763 53),Z6795,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3982 u78 78),(R Z7735 u95 95),(R u1 Z398 1)⟩,⟨Z1326,(R Z5087 u86 86),Z1326,Z1326⟩,⟨(R u106 Z2175 106),Z6022,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2951 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,Z4234,(R (R (R Z7852 u47 47) u64 64) u128 128),Z654⟩,⟨(R u96 Z1530 96),Z5247,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2388,Z6312,Z2388,Z2388⟩,⟨Z3331,(R (R Z7162 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3606,(R Z7440 u46 46),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z4614,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5463 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u60 (R u56 Z2677 56) 60),(R (R Z6672 u64 64) u128 128),(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩⟩,⟨⟨Z248,Z3791,(R Z7619 u46 46),Z248⟩,⟨Z1174,(R Z4817 u78 78),Z1174,Z1174⟩,⟨Z2022,Z5720,Z2022,Z2022⟩,⟨(R u117 Z2843 117),(R Z6844 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4021 u78 78),(R Z7766 u47 47),(R Z462 u42 42)⟩,⟨Z1352,(R Z5113 u86 86),Z1352,Z1352⟩,⟨Z2198,Z6094,Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z7051,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4309,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5293,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6374,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3385,Z7220,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z5521,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2726 53),Z6716,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z310,Z3833,(R (R (R Z7659 u64 64) u95 95) u128 128),Z310⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4854 u78 78),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u56 Z2046 56),Z5801,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4124 u86 86),(R (R Z7802 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5163 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2230,(R (R Z6168 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R u60 Z3077 60) u64 64),Z7084,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4362 u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1718,Z5328,Z1718,Z1718⟩,⟨(R Z2503 u128 128),(R (R Z6446 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3443,(R (R Z7261 u46 46) u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,(R (R Z7521 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1044,(R Z4768 u78 78),Z1044,Z1044⟩,⟨Z1962,Z5558,Z1962,Z1962⟩,⟨(R u117 Z2747 117),Z6759,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R Z7699 u95 95),(R u4 Z351 4)⟩,⟨Z1291,(R Z4897 u78 78),Z1291,Z1291⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5868,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2934 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4186 u86 86),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1497 u95 95),(R Z5208 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u60 Z2259 60),Z6234,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3209,Z7131,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z845 65),Z4417,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5371,Z1787,Z1787⟩,⟨Z2598,Z6526,Z2598,Z2598⟩,⟨Z3503,Z7301,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R (R Z7391 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z916 u86 86),Z4532,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1827 4),(R Z5429 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z6630,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z207 65),Z3763,Z7582,(R u65 Z207 65)⟩,⟨Z1135,(R Z4798 u78 78),Z1135,Z1135⟩,⟨Z2004,Z5678,Z2004,Z2004⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6809 u95 95),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3989 u78 78) u91 91),Z7743,(R u65 Z421 65)⟩,⟨Z1335,(R (R Z5093 u86 86) u91 91),Z1335,Z1335⟩,⟨(R u106 Z2180 106),Z6030,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z660,Z4250,Z660,Z660⟩,⟨Z1564,Z5257,Z1564,Z1564⟩,⟨Z2433,Z6330,Z2433,Z2433⟩,⟨Z3351,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7451,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4649,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R Z5479 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u60 (R u56 Z2684 56) 60),(R (R Z6685 u64 64) u128 128),(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩⟩,⟨⟨Z253,Z3805,(R (R Z7627 u46 46) u47 47),Z253⟩,⟨(R Z1179 u95 95),(R Z4824 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2027,Z5733,Z2027,Z2027⟩,⟨(R u117 Z2847 117),(R Z6850 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4027 u78 78),(R (R Z7778 u46 46) u95 95),(R u106 Z476 106)⟩,⟨Z1364,(R Z5131 u86 86),Z1364,Z1364⟩,⟨Z2213,Z6106,Z2213,Z2213⟩,⟨(R u121 Z3036 121),Z7058,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4314 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5301,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2481,(R Z6390 u47 47),Z2481,Z2481⟩,⟨Z3413,Z7227,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1925,Z5527,Z1925,Z1925⟩,⟨(R u53 Z2732 53),Z6732,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3840,(R Z7674 u46 46),(R u79 Z322 79)⟩,⟨(R u57 Z1245 57),(R Z4870 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2058,Z5809,Z2058,Z2058⟩,⟨(R u57 Z2918 57),Z6899,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4131 u86 86) u91 91),Z7810,(R u4 Z557 4)⟩,⟨Z1455,(R Z5176 u86 86),Z1455,Z1455⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3158,Z7093,Z3158,Z3158⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4374,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1738 u42 42),Z5334,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6482 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3452,(R Z7275 u47 47),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,(R (R Z7536 u47 47) u95 95),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4773 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5571,Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6767,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R Z7708 u46 46),(R u68 Z365 68)⟩,⟨Z1302,(R Z5064 u86 86),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5966,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,(R Z4194 u91 91),Z7835,Z595⟩,⟨Z1505,(R Z5215 u91 91),Z1505,Z1505⟩,⟨(R u106 Z2270 106),Z6266,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7136 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z859,Z4472,Z859,Z859⟩,⟨Z1793,Z5388,Z1793,Z1793⟩,⟨Z2607,Z6538,Z2607,Z2607⟩,⟨Z3528,(R Z7323 u95 95),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,Z7406,(R u1 Z18 1)⟩,⟨Z938,Z4551,Z938,Z938⟩,⟨(R u4 Z1834 4),(R Z5448 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R (R Z6650 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z214 65),Z3778,(R Z7588 u95 95),(R u65 Z214 65)⟩,⟨Z1152,(R (R Z4804 u78 78) u91 91),Z1152,Z1152⟩,⟨Z2010,Z5691,Z2010,Z2010⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6823,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3996 u78 78),(R Z7755 u46 46),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z5100 u86 86) u91 91),Z1339,Z1339⟩,⟨(R u106 Z2184 106),Z6046,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z669,Z4266,Z669,Z669⟩,⟨(R (R Z1574 u15 15) u32 32),Z5266,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2437 79),(R (R Z6345 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3357,(R (R Z7187 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4656,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5492 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2715 u120 120),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3823,Z7633,(R (R Z279 u78 78) u86 86)⟩,⟨(R u56 Z1186 56),(R Z4842 u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2032,Z5741,Z2032,Z2032⟩,⟨(R u56 Z2871 56),(R (R Z6862 u64 64) u128 128),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4042 u78 78),(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z514 u15 15)⟩,⟨(R u60 Z1398 60),(R Z5139 u86 86),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2220,Z6130,Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R (R Z7067 u64 64) u128 128),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4328 u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u1 Z1672 1),Z5312,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6402,Z2487,Z2487⟩,⟨Z3420,Z7242,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3683,Z7501,(R u4 Z148 4)⟩,⟨Z1018,(R (R Z4754 u78 78) u86 86),Z1018,Z1018⟩,⟨(R Z1948 u46 46),Z5535,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),Z6738,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3859,(R (R (R Z7684 u46 46) u64 64) u128 128),Z334⟩,⟨(R u121 Z1270 121),(R Z4883 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z5841,Z2071,Z2071⟩,⟨(R u57 Z2926 57),(R Z6914 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4142 u86 86),(R (R Z7817 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1471 u61 61),(R Z5182 u86 86),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2239,Z6206,Z2239,Z2239⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7112,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4388,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z1749 106),Z5354,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,Z7281,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R Z7553 u46 46),(R u68 Z171 68)⟩,⟨Z1082,(R Z4779 u78 78),Z1082,Z1082⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6777,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,Z7721,(R u68 Z372 68)⟩,⟨Z1313,(R Z5072 u86 86),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u45 Z609 45),Z4200,(R Z7840 u47 47),(R u45 Z609 45)⟩,⟨Z1509,Z5223,Z1509,Z1509⟩,⟨(R Z2293 u124 124),(R Z6282 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z882,Z4490,Z882,Z882⟩,⟨Z1802,Z5402,Z1802,Z1802⟩,⟨Z2611,Z6552,Z2611,Z2611⟩,⟨Z3534,(R (R Z7352 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7428,(R u65 Z23 65)⟩,⟨Z950,Z4598,Z950,Z950⟩,⟨(R u68 Z1848 68),(R Z5455 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u60 Z2668 60),(R Z6662 u47 47),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z228,Z3784,(R Z7599 u95 95),Z228⟩,⟨Z1158,(R (R Z4811 u78 78) u91 91),Z1158,Z1158⟩,⟨Z2014,Z5701,Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z6834,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R Z4006 u78 78),(R (R Z7762 u64 64) u128 128),Z440⟩,⟨Z1346,(R Z5106 u86 86),Z1346,Z1346⟩,⟨(R u106 Z2188 106),Z6062,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7038,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z678 u46 46),Z4290,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 Z1644 96),Z5280,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2447 79),Z6354,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3376,Z7197,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4672,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5498 u91 91),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2721 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3829,(R (R Z7642 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u56 Z1198 56),(R Z4848 u78 78),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2038 56),Z5752,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u56 Z2881 56) u64 64),Z6872,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4046 u78 78),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u79 Z526 79)⟩,⟨(R u60 Z1410 60),(R Z5147 u86 86),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2224,(R Z6154 u46 46),Z2224,Z2224⟩,⟨(R (R u60 Z3073 60) u64 64),Z7077,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4344 u91 91),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u65 Z1698 65),(R Z5318 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6422,Z2495,Z2495⟩,⟨Z3427,(R Z7253 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,(R (R Z7511 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),(R (R Z4761 u78 78) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z6746,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,Z7691,(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R Z4889 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2080 u120 120),Z5852,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2930 121),Z6940,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4162 u86 86),(R Z7823 u46 46),(R u68 Z580 68)⟩,⟨Z1479,Z5199,Z1479,Z1479⟩,⟨(R u60 Z2248 60),(R Z6222 u47 47),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3205 u128 128),Z7122,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4402,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z5364,Z1761,Z1761⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨Z3491,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3739,(R (R (R Z7565 u47 47) u64 64) u128 128),Z175⟩,⟨Z1093,(R Z4785 u78 78),Z1093,Z1093⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6787,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3977 u78 78) u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1319,(R Z5079 u86 86),Z1319,Z1319⟩,⟨(R u106 Z2169 106),Z6006,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2946,(R (R Z6991 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z637 79),Z4217,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u79 Z637 79)⟩,⟨Z1519,Z5229,Z1519,Z1519⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6298,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3317,(R (R Z7157 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z892,Z4510,Z892,Z892⟩,⟨Z1813,Z5411,Z1813,Z1813⟩,⟨Z2635,(R (R Z6568 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3545,(R (R Z7361 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41237 ok41237)
