import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38181 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539279) (lf 1044939577221775382) (lf 90117)) (node (lf 3825541157) (lf 1035945568885194757) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 7600977392753112088630) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 1044959918857977888) (lf 2056363) (lf 2056363))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 855785095008026656) (lf 7379454317793767374980)) (node (lf 62125695688749) (lf 139647037456496) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297862) (lf 1035930175722487866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 124809066823768) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 837765197262700590) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 101717107957911) (lf 1026938369496236076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 9371927891819419615318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 5534689832924518449166) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813719) (lf 927843786745823290) (lf 120960239239248) (lf 2214813719)) (node (lf 21475229728) (lf 1035923579323858990) (lf 21475229728) (lf 21475229728)) (node (lf 134705812644005) (lf 1022418280012775438) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 8560009907512451268628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3359067) (lf 972865486348091418) (lf 1335435)) (node (lf 1400875) (lf 119855693824090) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8412679167994082541622) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 1022424878693253158) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017446539126980612) (lf 95666437472263) (lf 1044939577892864032) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 837768490630152236) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 8412643151291691417676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443547829) (lf 124809335406672) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145171) (lf 1135002772535476270) (lf 104466222546992) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1135032458745249836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558312547387064346) (lf 1144034160576036954) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114718431) (lf 6493974567954688507918) (lf 17114718431) (lf 17114718431))) (node (node (lf 11208532131) (lf 1135009369605242938) (lf 127558248546408) (lf 11208532131)) (node (lf 125907840311491) (lf 8412553066105004310580) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 1022424877485293588) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 122058408362004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3457381) (lf 14899707930) (lf 122887)) (node (lf 90673421184014633310388236) (lf 7516979205) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 9298185933928534933558) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 936845487771353136) (lf 17114718415) (lf 17114718415))) (node (node (lf 927837190414786694) (lf 112155286667271) (lf 1044956070567280672) (lf 927837190414786694)) (node (lf 1482805) (lf 1026920777309929516) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1135019264605683788) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 675616911664529420) (lf 16577781943) (lf 16577781943))) (node (node (lf 5973155865) (lf 98962489376775) (lf 999907980739133488) (lf 5973155865)) (node (lf 1531963) (lf 9297978763947629002798) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1035953266137808996) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 8560117990604973473806) (lf 3178761) (lf 3178761))) (node (node (lf 1026913085091496068) (lf 112159246516300) (lf 122060556337232) (lf 1026913085091496068)) (node (lf 118211393151171) (lf 9298086853637220974644) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807456308923179341512744) (lf 1022425977131155478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 846764700942467094) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 7674584212968361459744) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 1144039658604183652) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364581849158054887438) (lf 8412643141396086767674) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 15235268796) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 126452763508780) (lf 120958896865316) (lf 14026940559)) (node (lf 134702591025301) (lf 981896874993221676) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 9371927887421373104206) (lf 122610110882003) (lf 122610110882003)) (node (lf 1777849) (lf 7674593209172499939340) (lf 1777849) (lf 1777849))) (node (node (lf 10805747853) (lf 918834388467810358) (lf 990899682509619256) (lf 10805747853)) (node (lf 139100906021045) (lf 927837187193028654) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 103363489062924) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 999917874062229518) (lf 3195157) (lf 3195157))) (node (node (lf 127005338443943) (lf 981897977390645326) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 1144013269855109172) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 15235514394) (lf 909355) (lf 909355)) (node (lf 3293509) (lf 7305703369191469744150) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 7674737329858134196246) (lf 286739)) (node (lf 7046897705) (lf 117655261069319) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 8412634131997808754742) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 103365099675684) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885787659) (lf 3416479) (lf 8560118000500578123808) (lf 2885787659)) (node (lf 3288703017) (lf 819750793317302316) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 1026922977138868282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1022425980218163268) (lf 2007157) (lf 2007157))) (node (node (lf 3556974613) (lf 963865986829303854) (lf 120959031099430) (lf 3556974613)) (node (lf 101717107859607) (lf 119853210615852) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 8486529212276024311894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980484285) (lf 855766402102116366) (lf 16980484285) (lf 16980484285))) (node (node (lf 157232310468630) (lf 963872583899070522) (lf 14899970236) (lf 157232310468630)) (node (lf 13356277955) (lf 6863008549512073887796) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1022425976594284558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 999890386673778708) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3490139) (lf 122056931065882) (lf 1597603)) (node (lf 3020251147) (lf 1135026961791287386) (lf 3020251147) (lf 3020251147)) (node (lf 12248998395249496195084) (lf 981884780768084022) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523751535) (lf 124809335062566) (lf 8523751535) (lf 8523751535))) (node (node (lf 918813498284261508) (lf 95666437472300) (lf 990899680899006496) (lf 918813498284261508)) (node (lf 3959840803) (lf 981883680853491756) (lf 3959840803) (lf 3959840803)) (node (lf 941365585509941392) (lf 963882476886474828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 124809469689944) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386017198214) (lf 819754097288069172) (lf 972880885416919088) (lf 963870386017198214)) (node (lf 3825655849) (lf 138546787516460) (lf 3825655849) (lf 3825655849)) (node (lf 122610379350227) (lf 9371981937213971415130) (lf 122610379350227) (lf 122610379350227)) (node (lf 9408965512754617893054) (lf 990879888481452046) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013854883) (lf 1144016568994218042) (lf 999913479639531588) (lf 12013854883)) (node (lf 1026930679425286276) (lf 7600977391653600460852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 124809334915092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 122058542579732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3457383) (lf 14765506586) (lf 1171591)) (node (lf 1433647) (lf 138547391594592) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1135007169977909302) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 1044959919931719728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731791) (lf 117656670355500) (lf 6789194542823244169252) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 918836583665713196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7852466197) (lf 9371972922318135263308) (lf 7852466197) (lf 7852466197)) (node (lf 2023609) (lf 8559964867118130970636) (lf 2023609) (lf 2023609))) (node (node (lf 14563877015) (lf 1035926877187244037) (lf 999917876343930928) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 8043618181331607306286) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612367) (lf 1135033558256975974) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293449) (lf 122058408312846) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1035940073541779532) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 8486466143189543338036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 138003608682518) (lf 15638257893) (lf 15638257893)) (node (lf 3506491) (lf 7969714098252183502870) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3457393) (lf 7674593220167616217120) (lf 1384583)) (node (lf 105015105904783) (lf 126452897808486) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 8043744288718243676218) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 114361826566224) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 138546786959365) (lf 972881984123240484) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 112157702848556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1135020364117311566) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 7231916387398939181068) (lf 1040507) (lf 1040507))) (node (node (lf 14832377997) (lf 1035927976698888197) (lf 990910677626060856) (lf 14832377997)) (node (lf 105015911309487) (lf 963865985285799982) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 1022425976460066828) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 5903633724897170210836) (lf 3162391) (lf 3162391))) (node (node (lf 127005875364007) (lf 1026933973798649934) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 1135006070466281524) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 1022413883174158368) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 7674674279463350894614) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 999913476552523798) (lf 1204357)) (node (lf 15637749927) (lf 1144031962022789206) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 8043708257722201391158) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 1022425978070679588) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3539325) (lf 122058408460320) (lf 11476770955)) (node (lf 7583703057) (lf 963865983540641836) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 9298194943326812946490) (lf 62127843434573) (lf 62127843434573)) (node (lf 958565) (lf 124809469526084) (lf 958565) (lf 958565))) (node (node (lf 810731505810817156) (lf 1026916381478387758) (lf 990906278371524646) (lf 810731505810817156)) (node (lf 105015642742935) (lf 1135026961187029036) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 9298194958719975735382) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 999881590177972238) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 102263641866298) (lf 972891881472720976) (lf 270361)) (node (lf 14161600707) (lf 819754094670823476) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 124809469083662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 7674638249566820237332) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3408225) (lf 972874282441244698) (lf 172037)) (node (lf 11745452171) (lf 1144034161180262490) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 9371927874227233570870) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 124807187660848) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 100064484048940) (lf 999907979665391648) (lf 5301985295)) (node (lf 12148170915) (lf 1135006070465789996) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 7674485122781442850828) (lf 2089207) (lf 2089207))) (node (node (lf 2214797335) (lf 918833285130780679) (lf 882809992380973104) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 8043591159733843034158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 1135032458745249888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 990882087504740366) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 963882476215304199) (lf 7969930297422576746566) (lf 55528894308389)) (node (lf 56630687899719) (lf 8412634130898297126964) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1022405086409916438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506485) (lf 104463671181334) (lf 3506485) (lf 3506485)))) (node (node (node (lf 204807) (lf 3211625) (lf 120960238354458) (lf 204807)) (node (lf 11142328842871013457958) (lf 139647037456480) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707800064226900869260) (lf 7896125300132025040954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 1022424879901212728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 6442811397) (lf 7674638258362913259556) (lf 3288473613)) (node (lf 101716973740181) (lf 102261024309292) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650483863572) (lf 1144026463994773580) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2007273) (lf 6493974566855176880140) (lf 2007273) (lf 2007273))) (node (node (lf 12416458905) (lf 1135006071070359604) (lf 122058408656952) (lf 12416458905)) (node (lf 103916399648939) (lf 9371783754641110941742) (lf 103916399648939) (lf 103916399648939)) (node (lf 139652943790286) (lf 16845865059) (lf 139652943790286) (lf 139652943790286)) (node (lf 3244301) (lf 122058542530574) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 1135019265209892940) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 981883681256456244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 124805710135322) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 855774099220496406) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384581) (lf 3359091) (lf 846773497706709024) (lf 1384581)) (node (lf 7010555477762724118670) (lf 1144040757645852677) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 9298122885732774887482) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 14765490275) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 139646432804869) (lf 990906278237306916) (lf 1204243)) (node (lf 9002857885867424645268) (lf 981897974504865836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1035941171509903438) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 122058408296460) (lf 2089211) (lf 2089211))) (node (node (lf 14832607381) (lf 100063074762759) (lf 114361961513040) (lf 14832607381)) (node (lf 105015844192430) (lf 9298140893534214635566) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 124809469067276) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 792714901499101204) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447494) (lf 1135020364721520718) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027399365) (lf 7600896327959819272246) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 124807321747488) (lf 1941707) (lf 1941707)) (node (lf 3391821) (lf 936852086653059094) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 792721498568917018) (lf 1204359)) (node (lf 12416589993) (lf 1026940570868416602) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 927841586313281590) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 1044959919126413348) (lf 8389500973) (lf 8389500973))) (node (node (lf 909820592747806859) (lf 3441023) (lf 936853186835775520) (lf 909820592747806859)) (node (lf 97318457376912) (lf 95665028186156) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192721) (lf 9372080998813587701818) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007269) (lf 124809335324742) (lf 2007269) (lf 2007269))) (node (node (lf 5838921751) (lf 95665028186117) (lf 846777896827027504) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 7516979244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 1026940568519573594) (lf 14564384921) (lf 14564384921)) (node (lf 210015244730478) (lf 936826793187557390) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 6509830161) (lf 102262098051077) (lf 120960776126552) (lf 6509830161)) (node (lf 6778560579) (lf 9371765743541136310324) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118798918) (lf 1022418280415428628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506477) (lf 990893083023835156) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1220741) (lf 3514795) (lf 122058139172890) (lf 1220741)) (node (lf 24741897609229) (lf 126450683084805) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1135007169977778230) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 1022424879364341808) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 102258474057735) (lf 999913477223612448) (lf 113811198697611)) (node (lf 12282388627) (lf 927841584031383596) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 9371927886321861476428) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 846758103201513484) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 963869285229969460) (lf 122058542809136) (lf 3825410069)) (node (lf 12416639129) (lf 9371756733043346669614) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868874) (lf 1144040757645852768) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 7674638246268285353998) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414891845003001860) (lf 981896878013235276) (lf 122060556255302) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 103364160151574) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 122055857225750) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598033) (lf 3359083) (lf 127558247841818) (lf 598033)) (node (lf 105015240155307) (lf 125353251962980) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695823) (lf 9298077849736501100602) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 124809335210040) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 125353251864620) (lf 7305739405685070168100) (lf 5436219409)) (node (lf 103916265447589) (lf 1135009369000722476) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 9298122896727891165262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443580601) (lf 7674566187574735667212) (lf 16443580601) (lf 16443580601))) (node (node (lf 6107127819) (lf 1144013269854748679) (lf 120959031246904) (lf 6107127819)) (node (lf 1126004373065261226) (lf 918829989012013102) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 193520556769312) (lf 1022405085738827788) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 999907978457432078) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952419553286) (lf 1144026463994478599) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 9371927873127721943092) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 15235252250) (lf 893003) (lf 893003)) (node (lf 3522881) (lf 999890386807996438) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646737) (lf 3506547) (lf 7969786161343779700768) (lf 1646737)) (node (lf 8781505959783715618958) (lf 138547525812336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 981886980865081402) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023635) (lf 127558584074344) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 810743599364210734) (lf 846773498109362214) (lf 10134659219)) (node (lf 65424767508503) (lf 1135020364117164076) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 9372081009808703979598) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436586065756268) (lf 8560172032700990390284) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 120958896832660) (lf 1135007169977434119) (lf 127556101046376) (lf 120958896832660)) (node (lf 139650796011694) (lf 1144009971320225838) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076771388835266596) (lf 1022405085873045518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 855771900062990356) (lf 3178789) (lf 3178789))) (node (node (lf 3288670247) (lf 981902375437156438) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 8412553067204515938358) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 1022431475360464928) (lf 1958059) (lf 1958059)) (node (lf 3359055) (lf 936853186164686870) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 7969876227838769135638) (lf 90119)) (node (lf 7046766629) (lf 1035945571099918422) (lf 7046766629) (lf 7046766629)) (node (lf 5302214723) (lf 7896125297933001785398) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 1022408385884373028) (lf 1663147) (lf 1663147))) (node (node (lf 1138699) (lf 3219847) (lf 7674674284960909033504) (lf 1138699)) (node (lf 3288719401) (lf 1144052852743716988) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 102262098362426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859763) (lf 15235530942) (lf 1859763) (lf 1859763))) (node (node (lf 945853788350218387) (lf 918829990421299246) (lf 122058408509478) (lf 945853788350218387)) (node (lf 105015777091751) (lf 117655261069356) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 117655261151318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208915598835820) (lf 666610811921399822) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214813711) (lf 927843786880041018) (lf 122059750867024) (lf 2214813711)) (node (lf 175925618933792) (lf 9298194936729743179822) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 103363623280654) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 6493992585651732906004) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3391835) (lf 120957016735770) (lf 1597579)) (node (lf 3154485291) (lf 119854284357639) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 8486466144289054965814) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371768524) (lf 1022425978204897318) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 9887797121270128132100) (lf 126452897726469) (lf 7305793446681575456800) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 918833285130780716) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 9298086866831360507980) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 1044959922079203408) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 1135002772669693998) (lf 882808892869345328) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 1144039658134208556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558312547386998810) (lf 1026940569324912730) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17114718399) (lf 855771899660337166) (lf 17114718399) (lf 17114718399))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 8560181070686570725444) (lf 11476967587)) (node (lf 125907840344261) (lf 837768494254080052) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 936830092997951508) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506479) (lf 1044938477575929876) (lf 3506479) (lf 3506479)))) (node (node (node (lf 188423) (lf 3506533) (lf 108864402407450) (lf 188423)) (node (lf 11068532859376786292748) (lf 8926396512) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323533) (lf 9371972910223507357750) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 1022435874480783408) (lf 17114718383) (lf 17114718383))) (node (node (lf 927837190347636870) (lf 112159246352428) (lf 1044957170078908448) (lf 927837190347636870)) (node (lf 31339638464533) (lf 100063074762796) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1144026463994642508) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 5903633720499123699724) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 98965106982964) (lf 990906279042613296) (lf 10268893333)) (node (lf 1414197357163462698) (lf 7527109347266800336942) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 138553297944780) (lf 9371981942711529554020) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211529) (lf 104466222268430) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 1026932874152804428) (lf 122060556402776) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 9371873829932193398836) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282128667113555558440) (lf 972859989528608790) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 855771900197208086) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3375473) (lf 990882088712699936) (lf 1106053)) (node (lf 131404458762415) (lf 1144039658738401380) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920481182758551566) (lf 927843785336537146) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974931) (lf 107764756799556) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 8926396460) (lf 122058408493092) (lf 10805715085)) (node (lf 103915996881045) (lf 112156629106732) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1026933971449806926) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 990883186882166796) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684894357) (lf 927841587856785462) (lf 999907981276004408) (lf 12684894357)) (node (lf 16980091067) (lf 927837188266770478) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 124807187365900) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 122060555796494) (lf 3227925) (lf 3227925))) (node (node (lf 100617059360931) (lf 113258623926350) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973352521) (lf 9371972909123995729972) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 15235530778) (lf 811083) (lf 811083)) (node (lf 3342661) (lf 7674638250666331865110) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 999907978994302998) (lf 548899)) (node (lf 11342766245) (lf 117656804786262) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 918834387058524214) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 124807187562532) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033271307) (lf 3441021) (lf 104466222415904) (lf 5033271307)) (node (lf 3288702993) (lf 837765192095219756) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 9298185936127558189114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 1022431477776384068) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 981880385338818606) (lf 122058542727206) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 1026940568519524396) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1026938370301657174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980353213) (lf 7231799294908138962958) (lf 16980353213) (lf 16980353213))) (node (node (lf 157232310468622) (lf 981886979388424199) (lf 127558248530024) (lf 157232310468622)) (node (lf 13624713411) (lf 7527091336166825705524) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 936826794463068174) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 6789194534027151147028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 103365904564250) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1135026961187028999) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 8412697182392592056374) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 138003608813606) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 95666571690028) (lf 999906880153747488) (lf 1171471)) (node (lf 3959840787) (lf 98962489376812) (lf 3959840787) (lf 3959840787)) (node (lf 114912791199888) (lf 8412679180088710447180) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 1044959922616074328) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 837768495663366196) (lf 120958896963632) (lf 963870385950048390)) (node (lf 3825655833) (lf 139646433361964) (lf 3825655833) (lf 3825655833)) (node (lf 122610379350219) (lf 1135026961187209306) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089213) (lf 999887087736193038) (lf 2089213) (lf 2089213))) (node (node (lf 8338730055520019054755) (lf 927853682350473292) (lf 8560226106682844512324) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 7896125296833490157620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 124809469132820) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 990906277163565076) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3506535) (lf 14899724314) (lf 1237127)) (node (lf 26941189349415) (lf 138546787385351) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 1144014369366868022) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722499121) (lf 103366441852984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288473615) (lf 117656804573228) (lf 846773497975144484) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 927843783054671916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7852302357) (lf 1035940071998275660) (lf 7852302357) (lf 7852302357)) (node (lf 16577798361) (lf 122055186137100) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805780629) (lf 1035926879268028468) (lf 122060556075056) (lf 10805780629)) (node (lf 11585104749883086422042) (lf 837765194645454894) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699579599) (lf 1144040757645934694) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 891817189354029070) (lf 3326217) (lf 3326217))) (node (node (lf 56628003282983) (lf 112159112429644) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486430125394151096454) (lf 963869283820683316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1044959918186889238) (lf 15638257865) (lf 15638257865)) (node (lf 3522875) (lf 990879889018322966) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3482023) (lf 999890387479085088) (lf 1646727)) (node (lf 105015105872015) (lf 1135033558256893957) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945543) (lf 963872581281824826) (lf 122609573945543) (lf 122609573945543)) (node (lf 679987) (lf 124808529936464) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 138547391594540) (lf 120959031083044) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1135019264605519916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1144027563506270286) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 7674638245168773726220) (lf 1007707) (lf 1007707))) (node (node (lf 14832607393) (lf 1035927978779656246) (lf 999917876880801848) (lf 14832607393)) (node (lf 140200551866551) (lf 9298122879135705120814) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 1022431474018287628) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 6789077440436839301140) (lf 3211543) (lf 3211543))) (node (node (lf 6715398561535624495238) (lf 1035941173053407310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399367) (lf 1144013269855240244) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1022418281220735008) (lf 1958125) (lf 1958125)) (node (lf 3293511) (lf 999900282412793878) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 999917874599100438) (lf 1335429)) (node (lf 11879653541) (lf 119855693693018) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 927841585239539766) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 936838889090973732) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 3359103) (lf 1044938478381236256) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 981880382318559276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 9371981919621785370682) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564533) (lf 1044959921273897028) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 1035923578652311557) (lf 999913477626265638) (lf 1237015)) (node (lf 135802505322663) (lf 1144034160575987756) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 1135024762163953750) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884832141422) (lf 792711602964217870) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 270353) (lf 1026922978548154426) (lf 120960239255632) (lf 270353)) (node (lf 14161633475) (lf 8412535051706494795828) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1044959917650018318) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 990888684977258516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 303109) (lf 3440993) (lf 120958090608666) (lf 303109)) (node (lf 12550758563) (lf 125353251864672) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1026920777310273590) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 103365905178672) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 100064618266668) (lf 8560181050895361425440) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 1144013269854748716) (lf 12148170899) (lf 12148170899)) (node (lf 712787) (lf 981896875395989580) (lf 712787) (lf 712787)) (node (lf 2023655) (lf 990869992742436876) (lf 2023655) (lf 2023655))) (node (node (lf 3825410071) (lf 918833289090400308) (lf 936853187909517360) (lf 3825410071)) (node (lf 101717107974297) (lf 810743596881182766) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967399051474) (lf 1144039658134208608) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3227907) (lf 7674593210272011567118) (lf 3227907) (lf 3227907))) (node (node (lf 55528894341157) (lf 963882479503720524) (lf 990906280519008326) (lf 55528894341157)) (node (lf 56630687883331) (lf 8486421107193269551156) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 1022407285433204758) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 882787994900316182) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204805) (lf 3260777) (lf 122059749982234) (lf 204805)) (node (lf 11142328842871013457934) (lf 1035953265466703877) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898132620) (lf 8043699252721969889338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 1022425979412856888) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 8926265388) (lf 990888686051000356) (lf 5435957261)) (node (lf 103915996995749) (lf 1026922976333217836) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367)) (node (lf 2007257) (lf 6789122472035066576908) (lf 2007257) (lf 2007257))) (node (node (lf 14563942553) (lf 1135006071204577332) (lf 1044938479991849016) (lf 14563942553)) (node (lf 105015911276715) (lf 7600977388355065577518) (lf 105015911276715) (lf 105015911276715)) (node (lf 139652943757518) (lf 1022395190134030348) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260685) (lf 1044939576684904462) (lf 3260685) (lf 3260685))) (node (node (lf 88858040197222780681601030) (lf 1135019265344110668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 8412697181293080428596) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 124806381305882) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 999889287296352278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646725) (lf 3391859) (lf 855780696961450016) (lf 1646725)) (node (lf 8781505959783715651750) (lf 1144040758115811430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 9371909862027747311674) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007251) (lf 15235514556) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 139646903238700) (lf 990910676283883556) (lf 1543675923)) (node (lf 1499191) (lf 113256140750892) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 9298194954321929224270) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056411) (lf 936853185493598220) (lf 2056411) (lf 2056411))) (node (node (lf 14832607373) (lf 100064618741814) (lf 118760008024152) (lf 14832607373)) (node (lf 1144019321196298414) (lf 9371927869829187059758) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 1044959917515800588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 122055723008020) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 1135020364855738446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 7896044233139708969014) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 138001461280800) (lf 1941675) (lf 1941675)) (node (lf 3440973) (lf 120958896750614) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 104464342319130) (lf 1335431)) (node (lf 15637815465) (lf 1035947767908483077) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 9298086854736732602422) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 1022413883576811558) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 3473791) (lf 972881983854805024) (lf 1155085)) (node (lf 11879694480) (lf 1135002771930857516) (lf 11879694480) (lf 11879694480)) (node (lf 101553310987325458780586000) (lf 7896134317226884448332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 138003609075782) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 95666438012974) (lf 855785096081768496) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 138546787385388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 1035947767908532314) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141422) (lf 120955808727054) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805772432) (lf 102263507779642) (lf 122060287754328) (lf 10805772432)) (node (lf 6778593349) (lf 7527109350565335220276) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798886) (lf 103364025933844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 104466222317588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3375461) (lf 12752224282) (lf 1351813)) (node (lf 26941055082509) (lf 126452763508832) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1144014369366736950) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 1022425978875985968) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 102263641554988) (lf 8560226086891635212320) (lf 783705509597364358)) (node (lf 12550824099) (lf 963870381587218476) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1026932871938179148) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 855765302456254476) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 981883680853491719) (lf 1044939578966605872) (lf 5972893717)) (node (lf 12416622761) (lf 819750796135940142) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766861) (lf 138546787516512) (lf 139103053766861) (lf 139103053766861)) (node (lf 3514795) (lf 999895883829346318) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 112156629106693) (lf 990910679236673616) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 927840485727911988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 124807187447830) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227961) (lf 6125039690877872898070) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335897) (lf 3391851) (lf 6493992592248802672672) (lf 335897)) (node (lf 97318524510351) (lf 125351842578439) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139599) (lf 9371864826031473524794) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 124809469427768) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 125351036813319) (lf 8560118002699601379364) (lf 9731956877)) (node (lf 103916265447573) (lf 1144016568389681196) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 981897974907617358) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443449529) (lf 999887087601975308) (lf 16443449529) (lf 16443449529))) (node (node (lf 6107389979) (lf 1144013270459334708) (lf 122058542874680) (lf 6107389979)) (node (lf 1126003273486450858) (lf 9298077843139431333934) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556703776) (lf 1022407284762116108) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211535) (lf 7969930266636251168782) (lf 3211535) (lf 3211535))) (node (node (lf 96218610196643) (lf 1144026464598868044) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028807) (lf 1035926877187604532) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 124807723647002) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 6789194535126662774806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3539315) (lf 990888685782564896) (lf 1384601)) (node (lf 8781505959233624260750) (lf 139646433361925) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 9298140900131284402234) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023603) (lf 124807724646468) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 810743599498428462) (lf 999895885439959078) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 1144027563506122796) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976533143) (lf 981902372954128470) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065756268) (lf 990900779068473356) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 120958896832652) (lf 1144014369836744758) (lf 120959433932868) (lf 120958896832652)) (node (lf 3825606689) (lf 1026916380069101614) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132933) (lf 1022407284896333838) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 7674566191972782178324) (lf 3195173) (lf 3195173))) (node (node (lf 3825541159) (lf 117656670437462) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 837769593765707830) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 1022435873407041568) (lf 1859787) (lf 1859787)) (node (lf 3440975) (lf 972881983183716374) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 286727) (lf 3244369) (lf 990899680227917846) (lf 286727)) (node (lf 3825606697) (lf 117655261069317) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 8043699250522946633782) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 1022413883442593828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1006739467) (lf 3375485) (lf 7969822190140798730272) (lf 1006739467)) (node (lf 3288719377) (lf 1144052852877934716) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 1135009369001033786) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 16846143678) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 927837189676056622) (lf 1044938478783889446) (lf 1220629)) (node (lf 105015777091735) (lf 1135024762163740716) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1135024762163822678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549853) (lf 5903624714399380570126) (lf 16980549853) (lf 16980549853))) (node (node (lf 2214780943) (lf 963872583764852794) (lf 120960776110168) (lf 2214780943)) (node (lf 175925618933792) (lf 1135002771931398190) (lf 175925618933792) (lf 175925618933792)) (node (lf 134706081079461) (lf 124807187382286) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3440987) (lf 122056528363546) (lf 1335443)) (node (lf 3020251171) (lf 119855828041818) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 963870383332311094) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 936839988602601510) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 138547525812229) (lf 7674728328156437577760) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 927840484519739436) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 9371873843126332932172) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 120960775381080) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 1144009971790233646) (lf 891816092124102704) (lf 963853893275631750)) (node (lf 1515577) (lf 126451354222636) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 9371972930014716657754) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114587327) (lf 7231844330904412749838) (lf 17114587327) (lf 17114587327))) (node (node (lf 12013838499) (lf 1144016568860000314) (lf 7969930296323065118788) (lf 12013838499)) (node (lf 918844288368394372) (lf 9297996781644673400884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 1022431474555158548) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522863) (lf 936853186030469140) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3408231) (lf 114361960628250) (lf 319495)) (node (lf 11068532857727317475340) (lf 7516979207) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 1035927977370370102) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040714415) (lf 124809335144496) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 113258623778860) (lf 6789149506826970382372) (lf 1187857)) (node (lf 64325255864357) (lf 1135007169977434156) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973368853) (lf 1026932872743518284) (lf 5973368853) (lf 5973368853)) (node (lf 2023657) (lf 7674521151578461880332) (lf 2023657) (lf 2023657))) (node (node (lf 10805780631) (lf 1026919680013271092) (lf 999913478297354288) (lf 10805780631)) (node (lf 1414197357163462682) (lf 7600896323561772761134) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 122610245099727) (lf 1135032458745348196) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 936852086116188174) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682161262724) (lf 1026932871938015239) (lf 127558248792168) (lf 1026919682161262724)) (node (lf 127008023044291) (lf 963869282746941492) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960348811304) (lf 124809334931478) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440955) (lf 7231844335302459260950) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3408241) (lf 6789149504627947126816) (lf 1187975)) (node (lf 131403519221903) (lf 126451354222597) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920480632667160590) (lf 9298086856935755857978) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974899) (lf 124807724630084) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 7516553223) (lf 1044938478649671716) (lf 11879456909)) (node (lf 134702322458773) (lf 1026932871938015276) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1035941170838765646) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019664322756792) (lf 999890386136907788) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832378005) (lf 100064484393014) (lf 990906279579484216) (lf 14832378005)) (node (lf 16980091061) (lf 9298086850338686091310) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 124807321583628) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 1044957168870948878) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427555) (lf 113258758144078) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1035926877858742324) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1022407286104293408) (lf 811051) (lf 811051)) (node (lf 3162439) (lf 999895884366217238) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7969930271034297679894) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1135024762768031830) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 124807321780260) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 3473789) (lf 936852087324147744) (lf 1812062219)) (node (lf 7583703085) (lf 918829986595848236) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 9371972912422530613306) (lf 1712209) (lf 1712209)) (node (lf 1024117) (lf 1022435875822960708) (lf 1024117) (lf 1024117))) (node (node (lf 12147925139) (lf 95666437881902) (lf 999906880556400678) (lf 12147925139)) (node (lf 105015642841255) (lf 1035947767908483116) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 9298185951520720978006) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 7674521152677973508110) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 157232310435854) (lf 981886982408585274) (lf 120959433949252) (lf 157232310435854)) (node (lf 14161584323) (lf 7600878312461798129716) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 1022431474152505358) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 846773496901402644) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3318163) (lf 104465416192026) (lf 1089541)) (node (lf 11745452195) (lf 1144034161046044762) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531337228) (lf 981884781841825846) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584210991) (lf 1044959919260631078) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 98964972404780) (lf 8560172043696106668064) (lf 3154255887)) (node (lf 12282405043) (lf 1026919677798285356) (lf 12282405043) (lf 12282405043)) (node (lf 114912791167120) (lf 963882477960216652) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798647) (lf 15235530972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 837768495797583924) (lf 122058408591408) (lf 1253401)) (node (lf 3825639465) (lf 1144052852273938476) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439179) (lf 1144034160576168026) (lf 121510733439179) (lf 121510733439179)) (node (lf 2081020) (lf 6493992582353198022670) (lf 2081020) (lf 2081020))) (node (node (lf 1351717) (lf 927853682484691020) (lf 8560262135479863541828) (lf 1351717)) (node (lf 1026932878649892996) (lf 8043699249423435006004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 1044959918052671508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 122060555845652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3539303) (lf 127556100358170) (lf 1368199)) (node (lf 26941189349391) (lf 138547525812320) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 9372080996614564446262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 124807187726392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 119855693643820) (lf 855780697229885476) (lf 5435957263)) (node (lf 103916265447603) (lf 963872580610506796) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531287650886631492) (lf 9371981929517390020684) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16577798329) (lf 6051252709085342334988) (lf 16577798329) (lf 16577798329))) (node (node (lf 12416393365) (lf 98964972896308) (lf 104466222612536) (lf 12416393365)) (node (lf 105016045559987) (lf 837765195719196718) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610177982670) (lf 9372081023002843512934) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178765) (lf 936853185627815950) (lf 3178765) (lf 3178765))) (node (node (lf 56628003266595) (lf 112157702848519) (lf 56628003266595) (lf 56628003266595)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 124805307432986) (lf 15638257833) (lf 15638257833)) (node (lf 3350935) (lf 999887088273063958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3506545) (lf 8560036935707285307424) (lf 1187973)) (node (lf 131403384938639) (lf 1135033558861054054) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 8412679170193105797178) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 118759873077336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 138546786959367) (lf 122058542710820) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1144026463994478636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 9298185947122674466894) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007675) (lf 7674674273965792755724) (lf 1007675) (lf 1007675))) (node (node (lf 12684796045) (lf 100063074762757) (lf 122060556140600) (lf 12684796045)) (node (lf 140200551866543) (lf 981880382721572910) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 1022435872064864268) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 7969669061156398088212) (lf 3277079) (lf 3277079))) (node (node (lf 8486285992611741450374) (lf 113258624057422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 103364831240224) (lf 1941731) (lf 1941731)) (node (lf 3342663) (lf 8560117995003019984918) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 122060555862038) (lf 1597573)) (node (lf 12416524453) (lf 119855827910746) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 8412643139197063512118) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 1022431475628900388) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 3383707) (lf 882809991307231264) (lf 11476787339)) (node (lf 97318457376912) (lf 95663954444332) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434513) (lf 1135009369001164858) (lf 62127843434513) (lf 62127843434513)) (node (lf 958517) (lf 1022431477910601798) (lf 958517) (lf 958517))) (node (node (lf 5838675991) (lf 1035923580733145134) (lf 999917875672842278) (lf 5838675991)) (node (lf 135802505322647) (lf 125351037239340) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438467608) (lf 1144031961552912470) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832141422) (lf 104463134310414) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 794657) (lf 1035930177802911802) (lf 122059750883408) (lf 794657)) (node (lf 8338874188302428700867) (lf 8486322028001467220020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 1022405086275698708) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440941) (lf 855785094202720276) (lf 3440941) (lf 3440941)))) (node (node (node (lf 565253) (lf 3473761) (lf 122057602236442) (lf 565253)) (node (lf 12550758539) (lf 125351037239303) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1035927976699232310) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 138001327194160) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431691) (lf 102258474057733) (lf 7969930276531855818784) (lf 113809185431691)) (node (lf 12550856883) (lf 837769590141796396) (lf 12550856883) (lf 12550856883)) (node (lf 745555) (lf 8412697194487219961932) (lf 745555) (lf 745555)) (node (lf 2023639) (lf 5903624713299868942348) (lf 2023639) (lf 2023639))) (node (node (lf 5972893719) (lf 927840488210939956) (lf 972881984928546864) (lf 5972893719)) (node (lf 12416639157) (lf 810743597954924590) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 126451354222688) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293443) (lf 846773496498749454) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 981896874993221637) (lf 999913479773749318) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 918833287546896436) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1022408384944848918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 936831191234068502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204817) (lf 3309929) (lf 14899970074) (lf 204817)) (node (lf 11142328842871013425166) (lf 1035953267547095140) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854107422429315212) (lf 918836585008037946) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488242360368) (lf 936849884207251512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288604689) (lf 6442811399) (lf 8560081973902582349860) (lf 3288604689)) (node (lf 103915996995733) (lf 1035930175722176556) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 963883576398102606) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007225) (lf 855771899526119436) (lf 2007225) (lf 2007225))) (node (node (lf 14564139161) (lf 1144013269854748677) (lf 936853188446388280) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 7896125293534955274286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 1022398488668962828) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 990899679691046926) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 1144026463994478597) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 981883682330198068) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 124806918242330) (lf 909421) (lf 909421)) (node (lf 3473729) (lf 6494001593950499291158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253521) (lf 3424627) (lf 7231916398394055458848) (lf 1253521)) (node (lf 8781442908838841073806) (lf 1144040758250029158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439695047) (lf 981886979791339578) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007219) (lf 14899708003) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 139646432804871) (lf 122060555976740) (lf 1812111379)) (node (lf 31339772796951) (lf 1026933971449659436) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976631447) (lf 1135020364117442638) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056379) (lf 122058542514188) (lf 2056379) (lf 2056379))) (node (node (lf 103364831641740) (lf 1135007169977434117) (lf 14765506748) (lf 103364831641740)) (node (lf 139650796044470) (lf 95665028595758) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 1022399588314824718) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522847) (lf 6493974571253223391252) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 1144027563976278094) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 8043618185729653817398) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115)) (node (lf 3457357) (lf 122058408378390) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 882793492458504218) (lf 1597575)) (node (lf 15637881001) (lf 1035947770123173978) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 9371873831031705026614) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 103365233893414) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 120959031050272) (lf 9887652990688889487364)) (node (lf 97318457376912) (lf 1144009971319816236) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901283135817486237712) (lf 8043708269816829296716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549861) (lf 1044959921408114758) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 95665028186119) (lf 999900284157624368) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 139646433230892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 119854284406874) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 122055320354830) (lf 17114783967) (lf 17114783967))) (node (node (lf 2617548835) (lf 102262098051079) (lf 14899970238) (lf 2617548835)) (node (lf 6778626117) (lf 7600896326860307644468) (lf 6778626117) (lf 6778626117)) (node (lf 108202919607636519910162470) (lf 124807187431444) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3359023) (lf 936852086518841364) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1613957) (lf 3391845) (lf 114361826410522) (lf 1613957)) (node (lf 11068262641749675245580) (lf 126450683084807) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 8486529194683838267446) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 936845486160740400) (lf 16040911055) (lf 16040911055))) (node (node (lf 927820697673220230) (lf 112155286667269) (lf 999917875270189088) (lf 927820697673220230)) (node (lf 12550824083) (lf 981884780365135916) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1035940071327137868) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 7231790286609372577804) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825475609) (lf 98962489376773) (lf 7674728336952530599984) (lf 3825475609)) (node (lf 12416622745) (lf 8412535048407959912494) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 139646433362016) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 855785093800067086) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 112159112298572) (lf 999917878491414608) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 8486430114392524308532) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 124807321665558) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 6493974572352735019030) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598041) (lf 3441003) (lf 855774099891585056) (lf 598041)) (node (lf 105015240155303) (lf 1135032459349426276) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 8043708259921224646714) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 1044959920468590648) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 125353386082348) (lf 104466222448676) (lf 10805715087)) (node (lf 101716973625493) (lf 927853678659469356) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 981897975981359182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1908953) (lf 6493992581253686394892) (lf 1908953) (lf 1908953))) (node (node (lf 50031738707987) (lf 837769595174993974) (lf 1044939579503476792) (lf 50031738707987)) (node (lf 1126004372998078634) (lf 9371864819434403758126) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401054597152) (lf 1022413881831981068) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 990906276760911886) (lf 3244303) (lf 3244303))) (node (node (lf 100616656707747) (lf 963883578881130574) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436416069) (lf 98963563479092) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 124808529051674) (lf 909411) (lf 909411)) (node (lf 3178821) (lf 846773497035620374) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646745) (lf 3252619) (lf 999895885037305888) (lf 1646745)) (node (lf 1450033) (lf 139646903238768) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9371927876426256826426) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 114361960783952) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 819750798618968110) (lf 8560081975002093977638) (lf 14161191059)) (node (lf 105015777091763) (lf 981902372551442476) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068439) (lf 981902374027870294) (lf 135804653068439) (lf 135804653068439)) (node (lf 208915598884980) (lf 122060555780108) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 120958896734348) (lf 918836587491065914) (lf 122058945560644) (lf 120958896734348)) (node (lf 21475295280) (lf 9298185929530488422446) (lf 21475295280) (lf 21475295280)) (node (lf 130307766132901) (lf 1022408384407977998) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 7969714097152671875092) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 117656804655190) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9297996782744185028662) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 124809335013408) (lf 1859755) (lf 1859755)) (node (lf 3457359) (lf 120959030968342) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548875) (lf 3342673) (lf 999906879482658838) (lf 548875)) (node (lf 7046832169) (lf 117656670568534) (lf 7046832169) (lf 7046832169)) (node (lf 5302214667) (lf 918834385984782390) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 1022418281489170468) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3391869) (lf 999900283083882528) (lf 1812045835)) (node (lf 7583703087) (lf 810743593928343596) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 1144016568389992506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056518695862450) (lf 127558584090728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3556941843) (lf 927837189810274350) (lf 936853187238428710) (lf 3556941843)) (node (lf 135802505339063) (lf 1144031961552699436) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 1144031961552781398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980484317) (lf 6493929531958414721038) (lf 16980484317) (lf 16980484317))) (node (node (lf 1812127759) (lf 963872580610506759) (lf 122060287737944) (lf 1812127759)) (node (lf 4765294659) (lf 1144009971320356910) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 1022424877082640398) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211559) (lf 990882087907393556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3473755) (lf 122056796831770) (lf 1597587)) (node (lf 3959791659) (lf 1135026961187028997) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386436) (lf 9298122883533751631926) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 1022431475763118118) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 139647037456389) (lf 7969876233336327274528) (lf 13758472331)) (node (lf 3959873587) (lf 963869282075574316) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199944) (lf 8043744298613848326220) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800663) (lf 124809335472216) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026202252887867526) (lf 819754097153851444) (lf 936852088397889584) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 1144040757645852716) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 1035947768579670106) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310257855) (lf 7674566188674247294990) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476983971) (lf 1144016568389681159) (lf 990906280384790596) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 9371783757939645825076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 1022435872601735188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 120959030951956) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3424615) (lf 118760007204890) (lf 581639)) (node (lf 11068532859376786243596) (lf 9060614240) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793800333) (lf 9371981917422762115126) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 124809469362224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973581) (lf 113258757996588) (lf 999890387747520548) (lf 1140973581)) (node (lf 64324987297813) (lf 1144014369366392876) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973254165) (lf 9298185946023162839116) (lf 5973254165) (lf 5973254165)) (node (lf 2023641) (lf 999881590043754508) (lf 2023641) (lf 2023641))) (node (node (lf 12416393367) (lf 1026919680147488820) (lf 990910677089189936) (lf 12416393367)) (node (lf 1414197357163397146) (lf 7896044228741662457902) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 140202699612375) (lf 1144039658134306916) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 120958896685070) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682362613892) (lf 1035940071326973957) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 8412679166894570913844) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960214593576) (lf 124809469149206) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473723) (lf 7674566193072293806102) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3441009) (lf 855775199403229216) (lf 1253511)) (node (lf 96218744414351) (lf 126452763590758) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945547) (lf 9371873833230728282170) (lf 122609573945547) (lf 122609573945547)) (node (lf 811091) (lf 108864268427334) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 9060614188) (lf 936853187104210980) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1035940071326973996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 113257214640206) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 846773496364531724) (lf 1024123) (lf 1024123))) (node (node (lf 12684894349) (lf 1026920779524898870) (lf 999913478834225208) (lf 12684894349)) (node (lf 138551150198964) (lf 963865984212058158) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 1022424876948422668) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 675621309711040532) (lf 3293461) (lf 3293461))) (node (node (lf 127005875298467) (lf 1026933973664432206) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1022408385615937568) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 855785094336938006) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 990906277297782806) (lf 1138821)) (node (lf 12416524455) (lf 1135024762902249558) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 9371864823832450269238) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 1022424878559035428) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 3506557) (lf 120958896832544) (lf 9597722763)) (node (lf 7583703081) (lf 927837185984806956) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 1035930176393625658) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 124809335308356) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 95666572099630) (lf 999907980068044838) (lf 12147957909)) (node (lf 105015642841239) (lf 119854284357676) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 1035945569556414550) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 990874390923231246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 102263507648570) (lf 122059079794758) (lf 1318945)) (node (lf 13624729795) (lf 7896026217641687826484) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1022435872199081998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326247) (lf 855780696156143636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106501) (lf 3375457) (lf 882802288551657498) (lf 106501)) (node (lf 12550791339) (lf 1144034160575987719) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 9298140897932261146678) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 103365904982064) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154239499) (lf 98965106622508) (lf 990900780410650656) (lf 3154239499)) (node (lf 12550840499) (lf 98963563118636) (lf 12550840499) (lf 12550840499)) (node (lf 114912656949392) (lf 9298122895628379537484) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986667575) (lf 127558584336488) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 918833288956182580) (lf 1044938479454978096) (lf 1677910037)) (node (lf 3825639449) (lf 7527082325669036064814) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 125351842578528) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371))) (node (node (lf 55528357404707) (lf 963882476215304197) (lf 122060556238916) (lf 55528357404707)) (node (lf 1630279) (lf 918833286473154612) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 124804636295190) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 792716001010728982) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3178857) (lf 972891874627551258) (lf 1630343)) (node (lf 26941189316623) (lf 139646903238752) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 7600977394952135344186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 124807321944120) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 119855827861548) (lf 7231916400593078714404) (lf 2214731789)) (node (lf 101716973740197) (lf 981886979388424236) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650886631444) (lf 1135019264605814860) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16577667257) (lf 6125039685380314759180) (lf 16577667257) (lf 16577667257))) (node (node (lf 14563877013) (lf 98965107114036) (lf 936852088934760504) (lf 14563877013)) (node (lf 105016045559979) (lf 9297996778346138517550) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943790294) (lf 1144052852273938544) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 120959030902798) (lf 3195149) (lf 3195149))) (node (node (lf 56628540137507) (lf 112159246647372) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 9371909858729212428340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241481) (lf 124805575901210) (lf 15638241481) (lf 15638241481)) (node (lf 3375425) (lf 8560009908611962896406) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253509) (lf 3539313) (lf 6789194540624220913696) (lf 1253509)) (node (lf 131404458745999) (lf 1135033558995271782) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606508239) (lf 963872582355566650) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023669) (lf 124809066807384) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252850316) (lf 138547525812268) (lf 7674728330355460833316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 963883575726948396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 9371972923417646891086) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 104466222252044) (lf 2072827) (lf 2072827))) (node (node (lf 14832279693) (lf 100064484524086) (lf 107764891746372) (lf 14832279693)) (node (lf 140200551833775) (lf 981880383795314734) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859747) (lf 124809334849548) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 720657306387431444) (lf 3326231) (lf 3326231))) (node (node (lf 8486322021408760414342) (lf 113258758275150) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 7527109351664846848054) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 124807187529760) (lf 2056429) (lf 2056429)) (node (lf 3375437) (lf 104466222333974) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1044957169407819798) (lf 1138823)) (node (lf 15637749925) (lf 1026940570734198874) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 8486430115492035936310) (lf 14698537163) (lf 14698537163)) (node (lf 8389501005) (lf 124809335046180) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3408255) (lf 891817190561988640) (lf 13624270987)) (node (lf 11879694504) (lf 1026916379263352876) (lf 11879694504) (lf 11879694504)) (node (lf 62128917192781) (lf 1144016568390123578) (lf 62128917192781) (lf 62128917192781)) (node (lf 2072821) (lf 1022435875957178438) (lf 2072821) (lf 2072821))) (node (node (lf 5838659603) (lf 1035923580867362862) (lf 122060555993126) (lf 5838659603)) (node (lf 135801968320663) (lf 126450683084844) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 9372081014206750490710) (lf 14564384969) (lf 14564384969)) (node (lf 210015244730486) (lf 882783596853805070) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 6509830169) (lf 1035930177937129530) (lf 1044949475510779984) (lf 6509830169)) (node (lf 1613893) (lf 9297978767246163886132) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1022413882368851988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 7969822183543728963604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155205) (lf 3490145) (lf 104465953128474) (lf 1155205)) (node (lf 837765199679471754) (lf 125353386082400) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 100063075106870) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 124807321878576) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 102263507337260) (lf 990906277968871456) (lf 113811198713999)) (node (lf 12282388643) (lf 918834384642424876) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 981896876469731404) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 6051198665889813790732) (lf 2023607) (lf 2023607))) (node (node (lf 2214797333) (lf 927840488345157684) (lf 120959031181360) (lf 2214797333)) (node (lf 12416639145) (lf 9297969756748374245422) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867820241098) (lf 1135033558256894048) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3416479) (lf 855780695753490446) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 981896874993221639) (lf 999917877820325958) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 9298077846437966217268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 1022418280549646358) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 120956345597974) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335889) (lf 3342697) (lf 127558113624090) (lf 335889)) (node (lf 11142328842320922066958) (lf 1035953267681312868) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 918836586081779770) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312604388730732592) (lf 1022431476971077688) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436088337) (lf 9060483116) (lf 846777896021721124) (lf 5436088337)) (node (lf 99517816152213) (lf 102262098051116) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 963883577471844430) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580633) (lf 7231844329804901122060) (lf 16443580633) (lf 16443580633))) (node (node (lf 6107127827) (lf 1144013270325116980) (lf 972881985465417784) (lf 6107127827)) (node (lf 1126004373065261234) (lf 918829987938271278) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 193520556769360) (lf 124803965206540) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326221) (lf 7674737325460087685134) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120682653817520134) (lf 1144026464464650316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 9298140896832749518900) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 12617277466) (lf 893027) (lf 893027)) (node (lf 3506497) (lf 7305658333195195957270) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1384593) (lf 3473779) (lf 7674638256163890004000) (lf 1384593)) (node (lf 8781505959783715651726) (lf 138547391594608) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 8412697184591615311930) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023651) (lf 127555966140515) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 139647037456428) (lf 6789194543922755797030) (lf 1812127763)) (node (lf 31339772698647) (lf 113257214492716) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1144027563506401358) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7674728317161321299980) (lf 2072701) (lf 2072701))) (node (node (lf 120957017686156) (lf 1135007170581987382) (lf 14899724476) (lf 120957017686156)) (node (lf 139650796044462) (lf 1135002771931267118) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 124804099424270) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359011) (lf 6789122476433113088020) (lf 3359011) (lf 3359011))) (node (node (lf 2751782949) (lf 1144027564110495822) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 837769592691966006) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 1022425977802244128) (lf 1958091) (lf 1958091)) (node (lf 3490125) (lf 882809990636142614) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 936836688792256538) (lf 1204363)) (node (lf 8560118009301034123428) (lf 119854284357637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 963870382258569270) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 124807321796646) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 122058542678048) (lf 9887797105876965343236)) (node (lf 11879645328) (lf 819754091852234796) (lf 11879645328) (lf 11879645328)) (node (lf 101553901350691461298454544) (lf 927853679867445324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980549813) (lf 1022435876628267088) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782161559) (lf 95666572230702) (lf 8560118009296671146032) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 125351842578476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558312547387064394) (lf 1135026961187078234) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783935) (lf 1044913185855062030) (lf 17114783935) (lf 17114783935))) (node (node (lf 87650737709102135901454371) (lf 102263641997370) (lf 127558114328680) (lf 87650737709102135901454371)) (node (lf 97926681079912863791333380) (lf 837768493180338228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 124807321649172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 120958896734228) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3424613) (lf 14765490202) (lf 1105927)) (node (lf 11068532859376786292772) (lf 126452897726560) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306960662733) (lf 1026920778115612726) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 1022431476434206768) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 112159112134700) (lf 122060555943968) (lf 7600842263877932630150)) (node (lf 6863008549520194945170) (lf 100062001020972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 112157703012428) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 7674512144379207122956) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959257) (lf 98964972765236) (lf 990899681972748336) (lf 5972959257)) (node (lf 833265998702641304) (lf 819750797209681966) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 1144052852273938528) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 999900281875922958) (lf 3383707) (lf 3383707))) (node (node (lf 810740302977712260) (lf 112156629106695) (lf 8560262142076933308496) (lf 810740302977712260)) (node (lf 127007486189767) (lf 927840486801653812) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227497) (lf 1022424877619511318) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 6789122477532624715798) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598057) (lf 3457387) (lf 7231862355198526914592) (lf 598057)) (node (lf 97318524477583) (lf 1135032459483644004) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551622) (lf 927843784262795322) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 12752224355) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 126450682658821) (lf 936852087592583204) (lf 11879456911)) (node (lf 134702591025317) (lf 963882476215304236) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 9298140911126400680014) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1908921) (lf 7674584201973245181964) (lf 1908921) (lf 1908921))) (node (node (lf 50031738707979) (lf 837769595309211702) (lf 7674728341350577111096) (lf 50031738707979)) (node (lf 12685107381) (lf 8043708253324154880046) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 1022418279878557708) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 999913476015652878) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 963883579015348302) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286981) (lf 1135006070466150452) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 124809065988122) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 855780696290361366) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646761) (lf 3449251) (lf 8560081971703559094304) (lf 1646761)) (node (lf 3288719405) (lf 139646433361927) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 1026922976333529146) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056403) (lf 124808529952848) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 837765197128482862) (lf 999900283486535718) (lf 12013723795)) (node (lf 101717107957927) (lf 117654187327532) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 9298140915524447191126) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598884972) (lf 1044956069225103372) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 990895282853150860) (lf 918836587625283642) (lf 122059079778374) (lf 990895282853150860)) (node (lf 21475295264) (lf 9371972905825460846638) (lf 21475295264) (lf 21475295264)) (node (lf 134705812644037) (lf 1022413881966198798) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260709) (lf 999887088138846228) (lf 3260709) (lf 3260709))) (node (node (lf 3288670245) (lf 1026938371710943318) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 9371783759039157452854) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 124809469231136) (lf 2056395) (lf 2056395)) (node (lf 3490127) (lf 122058542596118) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p38181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222441152c5883a4b0e20d802aa583104c207802aa57f1c4c255c4ab10454af615e802aa577183c449873f10c64ae61468650a56f198c38952b58ada15bc01552b38d4e1c4a958c88d0feb21ac3fa52af891a121a956c6512557221c4448864a553478443152a78c1e4a54328879d112a218a952c3630e1d4a8e44b87371046224c39f88850df2197428f52a18c521c4a94fc28d0ca54a7630f8604a53715a434e861d0b154a6611782768f4b49f4449473d8e7a1e9239cc6e90e714a5e43f8846a52b088c140825090b7216c2f45293876a167a948c84910d6206239cc2230e711e862f4882710d6217a39cc71b11361ce43d0827f04a14a3e1538342a51b179c231434b84560a9c1a5528b8292048a944c4b309b11c4e3748712a50f208444a87eea50b41cc941cfdf030240b2940c22b050e094293fc82124fb2254442527b90d61e8293cc0c30182007c03a8124a4ef07ac31f81eea4eb03e4088527380c21ef43a3c8610e8d49c615c868702020c72937c389079549b601d820b0342070a178c305067d0b9e173867505e149ae026820d04ba07aa934c4b90a65499e07e80fb0d0d49961578354a4c7048c3618124a4c30ab418e51cd8d82473292fc67b0d0a140292ec4e109d21a1a92dd25b20de082483f525b840a081c84452598072053404045a98ad616a430252578342070292ac69b05d5494e2b4856d074d492e84b83db214142b692590ad07ba42ea928c61f0ba5493e92790b307aa42b2927c3db07c2428a1c7c475071e0f22926c1a7046d492e1f283e1214949260aa83fb2485491e31e9245881a1812921c04d041e020227cc3710c860dd2279c4f909e61a1a920c3eb08d612b291fc04f07de020291ec7251efd48ee392907ca47315ac37886b90d0d48de19f92358d360bba3bdc8830ef5000e1058002a46705440cd4003809a06840f74001800e000c0008061076e1d043f2c8810fc91c0637392310a460d14410865f0e7e221438052318dce1f043e4873f0e762214414922f8a42148c32e922d8bb21c02915c66b0a4948a637486a90e35489e1fc8080a44b489438088850e7e1f0443883430bca19b2912c5d70bb619b41a1922390ea21fc3e2522180ea146a90fc4b30a1e136290ec645091547c625c86f323e214e420d83caa43722543e05219a422155a90bc895105d12ae39b8896894f129c03c84aaa42b1a1429c51cfa39e14e28fec48f0ab547ee2b086930c2a47ea8eec32706fd476e15782ee99e3208425a839d0e7e202426645898a1e155a1acc5690b110d5e1ab83590cea17cc3874ccb8d861a1a622c6f3082214da5f2c6e90c6a101438986630a3d2e0637991f08f871bbc31084110e1e19cc29b470799e2352c3e18d490e0e20a439d87c918891c1e6a58cf10e0e349c3e18d490d2e1bbc3748be517021c3a5f2c4b517c92e066a58cf10e0e349c3e18d490dde1ba42f9862119961004291815b191e476c1ad47078f86352434b86ef0dd214fc38785eb0bda17c43838b25170206548ee827f23af227c1c087d98e7a1f62622c6970dde352c374889d188a14fc38785eb0bda17c48ee87071701311644e8d4b1a4e1bbc37491dd0e2e1c645c086650bc2484c64791d7188a47f2909c15b069548468f0882e988b1ba46224be58a7e15046938ccb0802147a3e1c6e917ca1f0c647520f874200aa906c6f30972151420b8530a3eb1bcc25c8545082e14e25f2c6e917ca47d4442873f1126311638b87190d5218dc6228369170147d637491f4a4171a3c30c86fa97cb1ba4903822f17022c9431b86190e32224c39f888524120abc5f2868f0df5482637a8356a40f1bd41ac4cf19a9633c437786f30dea35246938c8f1a1f056c6874cf19a961ba46788c8f240e1cfc44283631a9247d68fa86fea40f224c6a58cf1191e1ba438b871923ae1aa431b8c45170208bc1b4835c99e31ba46788d490f871f0c442873f0f82224c38b87190cca17841a147c38dd2481444b87370f861bf432f8343044e2c92902c6e92409343e3748d0f0e7e22148fc87c30e6e225c902c7170e3219642ea86faa3f30d1432f91f8a407225c900c8890f85343e37487c111260d14332871699e31ba490087c30f921cdc39d889710521ba438b87190cc61a9c2ef86351a1e33c49028527240548160ad92039a4e12e420b853f0a6d48061b28b2517ca089c8ffc2a5068547f61178354a3f706cc2bc51f9868e176c37d51f78dd22084411873f0e6e221444b86f90baa1c4a8fac619164947ce0ad822b0a4219ac1a551f1882e12e429c51ef8dd218dc11191ed8e2a47ae2f4889710b7222442d51d98dd647628f4c38907d21a641d451e78dd6056c1a351e584fe18dc1be871523c71f3c8f0c8951125477e30c86fea3bb18dc38c51db8dd6352c20091d7112e1cdc41191d9896a147a8ebc2b5188a4756354871694d31cec44e47078dde29a4647822f0c0a1c1c3848d418a6e1a141ad4a698dd234d45348a6723ae1cdc6a091d51995475e37486ef112e14fc38b87190d4e18d46878cf1097215142984d418a7e202c3e18a6914ce1bbc8eb861d1a822c9411383430cbe19ac29b84b91a1e143c1ce84cca3af1bbc8e951d58dde188429d91d38c0a08b411891d18a6e473e25f84c1005547362b5863f03d216c28e5c6bd0e5147261ff83b508bd471e03a807b053d) (ReplayFast.packedGroup 6 0x499637a9264871f013c1c752578416495a0f5c04d03d507b602681ec83df01340f741f3809a07ca1e6c04f07990f4602783d08797013c1e543c9809e0f221e7c04f079d1ca63788728a3971bc48e541f1809a07c20e0c03b038114d637985348a671bcc299435d8dea0d7229cc6f30a7114c637985308a6f1bcc29b47c38a761f0a0d5c56f03550e562b68394817f012405f40c38092030a2d8c56b0b6104960258124824f012c093412b809604aa094c04b0251030602480c08177012405d40bd809202f2054c0370151044601c81108247012c091458b8ad2162a2c7c5690b1d16be2b585ae8b5b15ac2d645ab8ad616aa0dfc03b037d071e01d81c6838700ec0e141c5807607121d3c03d074d0e9601e83a4875700f41d543a9807a0ea21d6c03d07590d5637a835486b71bd41ad520b8dce482a2c6c5690b1916462b485908e1f1bbc38753a380924e8a988c6f326214b2e02692caa4a700f492951e9807a47a2397c72f0019127e06c83d7093d4ec605d8095275f025c30253ad80c2042c3b08742a7574eac143828d15354eae5c2827f16514ea61e6856d07221a1a9d3c687020643129d2c5fd046a08cc34390d9897612f401550c58bfa17ec04c92b494d343e488c82f71fb91ffe1939379036643642cb90c48e371ba431a84630e3629a43ff53a381c211a49d0c09701794e7e117836904ed4e76024804d04e94e6e30a81b3047d4e6631986a50e354e5e1ff848f08c50ce619c811f063d4c5608f9314a72b103424353158a32140a980d0971e46117484c5023809601341914fc59e4a3f140c3901c9f97408c7e581871e51166e2b186330d5a166a443d315110d166e0e8859a91271b9c44947c1a6021f029c9c68b0c221bee37386faa7231ebc3cbc86b0f2d4e3e20291d8a71b367470582c31c994e2e1af9389807200ec34d91daa4fb478c1bf51ff84564a3a37ec6e70df945e611591fe91271bec93e8892a2df45bc8bc47fd90d61ff28b7c57322dd4e1e0ca837ea70b22443ec837ca707138c343537983664de29bbc1b326ed4e0615f8686a6df1a6c9b7537f855e0a844d0937d8dda08ac1a1537b855e0d7c17753798c2a158434982a3064e15dc1648841908221ac3d753778d26158430a827f044615dc11f9375907e21fc3ca537384fe23aa9b8d27b0f8d488e911866ca6df00e401d82ad26dd1e7644a879ca6df0cd4176536d83ee38b29aed35d00c14dae030935d01494da690d87ce9043208444a882f0aad4a1e9438426908f211c43f87faa6cf0ad418d536590d621029b1c62f0b311d1643e874500c1127e24f9347a68e01829b0c68b0c22158417681ad0aee1bec9afc83f10fe222a12ec25d03d91da64408768a69f05449a74873911221cc336476191061d829aec74f0e854d6e35286ad18992e5e15282a7172d4d6617d88990f6f21fc3db53578d2621d643f88750cd91eae44487aa8eb322043ac535586ea09ca9a9c227251d136635584d925221662401c8030e9f220c3a7535182a64d3e0748080a69b03ac0404a199432285c040534b946628dc040534980c206dc3bd8742a68f1d1443e88048efb21f43be534581c202029a1d1e306f94d060aa8080a67f089c1a3533d8266050426d522da3b21a349164527868e4ccc293533b89720e441e4531f8de614d429985f7263d4ce6075819b266f01f42565335857a0aec96053338f961f6c41553318dda4752997c55b242f485c410532da38e4cae074819a902f21fc40b532990721ffa8f6c6290d4e47b2993c7db0f9521264358848a64b18e4058827f04a5224e44987c10e2b1ba438a866506854c8e4188558a643486c442531f8cf21ca2947c6ed251d48ae376815b23ce0d142f3922aa63b12dc28f531b8dda056c291531981da12bc03f829e8e7f20840ca873f105e156a98bc6830c094c5644488308e6f221c39b883125d54af637a836d0c86181420e841b257a0d723fcc8950ff14a4e2b19292a627037c05e52bd85764af2988c5fb0d0214da95bc3b50b3120de41b92b6a61f16d4328530d82323ff2985c27f07014c26206844ca60f0fd404053058dea47441ad8d4105760af496247478e8e01828e8c6f50c0608cc11a91d08f7721f43dd47bf905a1efa981c4b709b54c0639f879090bf217c2f452ff8dce1a9c38b52c38dea1a1415d82bd258614e297ec6f50a661a141ae52fb8e6e221a97cc4910ca54a8e37584010c2e4a8a97bc22f0c094bd69608604a5e71bd4117836d0c861ca433d835ca5e31f3c1c052ef912a208295bc6eb0a4614842ef92b6a42b1bd420e921525d91c663748718a5db1bd411a835aa5d706542ad52e9878e4732973c6350e310d5e37a83568dff1b9c30c827f0dfe4b961c092e3910e22243e852e18ab648be90b87f8906f1b9c44988970e7e1cdc4428823245d1cee39d8836a5bf18a491452dd8a1e136a14dd27d0f390a5e14d8077052d4b6e0558486a5b3185c37c52d790421cfc284c8630ca5076e0ed827a8a07142433c8502a5ab18dc91452d38832105401546f98dd21be43d292d18dd21a9431787148b3f158c2cf52cf8ad618f41e386bf0b611c0e3468702a59b0844105858aa59715ac2b781ec90b31cfc42c85e890531cec41452a58dea4a92964c6e925921be4442873f1042224c5f252c9880a18d437486590cba1c4c255851ea58f)) (q (ReplayFast.packedGroup 6 0xa0c62493b1186e0654a1b926918494f1e1418c49276230dc29e8c0b0d1a1bf4447873b032a156c2478c19082e0654a1b8c2512e312e429c4283850630b24b6c617277e484a3b8c61f07510a0e62493b105050a162ec86fa850712d44b68971186e4f543b8879f10621cb40ca93c727da15642ad88850a22144c24692ef271e47642908c190bce0ff42ef815702b619042438bfb01564bcc0c68b3f0236094c1418285279950b63228604a76350b4625943b189230dc0ca944327623092a21c6a70a1e510638b92110ab14ec66258195276212e42a28c1925ce227439d855b091e302c208853b0a6d50b6a16943ba7621bdca1d872ca87f104429e8536a87b0abc343543b8a8e309461b9439832a50de346850f285f1bf4a13c8870ab1505e1ad822f06f14ec6a179417285e30b49d89426a68f4d1c24e542fa85e153c2a89421986e30b4a108c0b257b312c909882710524d9444e92d10e0e1afc1e3863d257a16aaa10cc2d081a312c61b84b528423124a1894358c42056c5fd8363286715043875431832a1484415882925de1dd444e882f03164b4438c855b01561c1c312848d078e1212a10cc4b186e47dc35294210e0d50be9d8942d8e5631221abc36306ad4fa604a80c2a76330b461b819527da30949f493b0a84f509c62551f7896a47daa0dc6b3283550ae1e38480a84b1a34353850f284a156295ec5c9257a184c61f54218d6612d48fb94210d4e30fc61285c9078e5032a14c38d0749509e34b86991892508461f542385421a5443a51f78d1a4f548fb851f112e508aa12c831105e4bec8f086fb0baa1c4aa11c5df0e25508634884b527aa184444b86fb110a4bbc28f941f8bbe1c6295ec5b30b924af461f541d8b660ebc2d5541b8b925032a0cc8290a41505e34b8c48a81b16ac2d785eb0c7e4b34a0681eaa82b1e9437d5413910a478438c5411834a06faa07c1bf0b1d50360d0858aa80f0a94a03540b87120f22a04d3c5091e4ee444754078df64c841a25405911e1cec9cc54038c26143c34884b3073a133421387f5101d500640d8776a7ff18ec35c83ed07f616aa9fec21103d54fee34d833ea7f31a349e253f786c60dd21d1c61f07460d629fac6e9054a1c4c9f9c873112d4f2e30e93caa7e30e749ed53ef828e048a9f6c50f26474f5499153eb86be0d6a9f4c829111e4f1a9f3c219067d4f9620284b7108a212c963932910361494232818709bd4f8e3a1878d03a54f8613b8279045a07ba1aac22f06a94f7e3e58822a7bb0a941a252b78c264ada9edd34f24254f6644b92c724254f5e30c86faa7ab4b1c97d91cea7a7008c05d53d1873a143c259869109994f3e08d93cd8ed21cd29e5c69d06b14f2690b8558a78f218456153c58c2e1bea9e1d27f0df94f06247887ca77f49fc37d53bd81c203029ddc1830ab54ee639d8556a76f12dc9dac4010a3d4ec62a5854718324e3c6165399832a15629b5c213038d4d8e10d85d2a6c3101428f534f899a2034412533fa5de476298ec5030a0212f409152bd8d224ade1ce8574a54f037c06052958446215a056c0ad2459120e2fb8482a4f30e241e6522d8e5e1cd2909c40123b1127e023849ea3f300bc9b551f18dce4d828f6c22f2579149e3768526a3cb1ba48f651df8dce48928eac049276113662b184d8a39f1b9c91651c985024a9a8bcc6f3239d350637391f8912b1ba48f248898d564ada39cc6370e71220e02791f091031bd46a0487f8dda484a43ec631239121ee374939886731ad419c48798dda45e243bc56326c50976026825c90e308649a7486b8dda4cfa434c6eb2639218637391de85e3051c178485f8c5a4a5242ec04b24f1076e11681da90a71ba48ea483d81ca0a7a2cec5630b390d1e37683468aeb15842ba410b8062042a2ccc5630b3106de01981b6837300cc0dc41b5806606d21cfc035073d028601780a0814700bc051409d805e027204fc02f013d029601780a48237010c08d40b3808202ca0eac04503a9075e02281d683a701140e941d9808a07621dcc04707710eee02383ba876f011c1db43bd808e0ef238bc6e90e2d1e4e44487928fe322243f8480b9112202a41cc88910791d2644a8748833f22540cf4813912a204a3c5c8610f151dfe430877e8ea721843a947e990c2214a3edc8610fd11cce43e87328f1321f43c4476390fa1d8a3d9c7db0f651e6e3ed879a8eeb1f6c3ba481b9072206a408c83910211fde41c87f68ee720e43b9485790d6217a41fc86b10d11eb643f87ac901b21fc40647e390fe20fa3e6c7cd0fc521563e68856900f1f3440347ed8f9a1fb2416c82d10a91e9e41687a68f1b20b43c64781905a1e02398c8830e611f7e44187de8e5f2204397478591021e12336c87b0cd91dde43c866c8e9721dc336474990e219b22f4c85d0bd1067e3bb819e80c31d2c03047438e9201823a0c74300c11cd63a08060801b1cd400647338e660032398c73100191f2e3e587db2767227c389482382b60d1433586e9068e179c33285e10e26225c44488230a494b9e37492e686871bb41a143458dda0d121a4c6ed0691148e37585228a3f1bac28f45218dd61482292c6eb0a4915de2b085768af315842bc53a180924e82945c04b25154c4e0249312a677013c99d52638096498a93bc04d24ed4b362b492cca4eb00e493a526f809e49ba934c6f324d1) (q (ReplayFast.packedGroup 6 0x4b9c5b154c98966133aa63c1450251349e06e80c08e0b21f437a81591442289468e854f29920d8c3828d27032a1ad444f87d9298e533aa69c63d03ce16c2a67ca2514420a0ca5a91dd17a952d637a94b4a99321f439654998c7a18129f9c6370e254c960c38f2290fb1cac37a94990a5215242a3853d0e3a1c84392945f264a4fcc69d8cf51a26333c59494cf091e0ffc30d883528061fd43fe8d45084e21f42b48699072e352434385c90576163ca6485aca64b517c446888b111e49ec3db873b299e339c6818bdd264a51e4141532596320ad4a10835d16ea088499254cf832a15642ad850f299d53461519460a99f335ca66c48f195952be15a831ca93305646958d1d032a1c94a4c828328be2c3c5ea886125c6477241bc50f106e4b72a56c32506fd5266a108b6f0dfe2c3aa46c22f2901349e696854f0aa24b4442987191a4e0a0c31b83c7239a2dbaa27c88f240a34b429e93f919a14fce346949888eb0ad41b5920882b305649f98541291a4fcc28e8829113a11d40ad944f0a9e154464b92d10e32214c6478637295e0a0aa18c50f0ab111d6414889d10564c9c9f9944f08ea21aca518b2a88eb14742a8854f1906325ca18885325a21c6423a8283191e18dca5654cb8c265212a60c07505390e461c884c2a957100421553f3a89e0564377851d0a9e15041b194c129561a5c35a93f305060ad41ad85fd0d0e12c428f8401139e272ca3b53f3a426273c4e594b527e553061b186ef105620a43ec889d0e0a1ad4a6088530e320a0c31b82b52842246c48f9476a9831ad453e8a811a7a0654a65828328ee0abca6054cb950229f435a94c7856a51daa60d1dd17d552d61579476a91f2f7469781b3163150c638b8663286151e608c86af05f54b86a008195091e4b82a27c72b02b1508615a836929854c0e3538716a463056c9184159a96a05649818c9502b64c6c29085e70bbe1014331866b096e0d2467a8d13264e152c44f87131a9d4c0e39681591a76065498182b506d6530c9d5829720e605ac904530382b234ec0ca94b505064e3c67a854b1a26143c08c86af260620de2ac8813902620ba0acd4b50a3a0564a10854f0aa2513c41b8282a89f51e4a608c96a8430564a5a947d02b6320c0ca948f27da50820acc1590e591eee33185df0a3d0566a2794b50d7a0daca63851d056a0d74119822f292e223493d920902e605c40b5945f052e08840ac87bb032a060c5ba8b1923b209fc2ef82528f773b548398f7901a20ad41798543292e107c448809f0fb21d441bf87bb064a04e4102833106360b0c82e94c9841606faa63d4b528f9530635491f6a96b20ac99394bf298232540ad94b485f70c9c15182faa9834bbc41794bf1a7606542ac872d0e4a209c93d850f1a26152c67a94c1056a2ca4a618b85275653161119454a98708bc1ae54c1a97e34ec0ca872d0e4a20ac3ec828328be47745f4547982b651e2a5fc829111e525aa5ec3352939481644e888f240952ee0ad8d40a973318c2478c56a96f17e41ae54b590d62ca2a59c2b50d0d52c61cb8590a94720ac4149327113a528aa57c3c7295b47345a6548d896a484ca468520a7e71bac9f954aba426150466854a98c7a1afc1e385aaa94f06cc3498576a943179c1a44837a94e20dc0ad93d5112e5282a53cc97294b056ca3e54a38e321c5c2f086650691528664b8c8325a21c1c1e391cd169a527e31b8718a93b0ab492a549b8da216aaa4cd4630df5525e34686fca92b1a642c85493856e07b2a48c2ad066a0ba2a47d47d02b64e3c631548d82b6315aa45c1b3059152263088619163d521e321836d0e5152161ce8578a82f0d7c157941728bd513ea27872ca8c7185ca31548186be4992a27c2830e4a513aa3fcbb5091e2efaa27d4810a9612d4a3f8d030d1a1abca43888525de147c2f1944f28be0a8c5ee547fa902152c0ca947f28be473c44887d923ba4fb45e5547f832a20a444793ed28fd5206a4281952901521e4308b18a90b517ca4291cf11221f648ee938f177d521641588290fb2223c8ee8861155d517e1af945ea9070abc9d29264a903339c346938f1052223c9eb8b18a8ff2184581547d896a1482a3dc6fb0f4a1c5aa3cc2a7246151de9d2835aa8eb1afc343542b8c7a50aaa39c6a106b151c634c941aa8df178c28f546d8c2e32faa35c08f005551a635985b0a7e74fcc5da54658286048a9f9c4b50d520a8c34a946527e6147aa33c1d104a14fce2ef85e327e648a2a32c6a9104a20a443a889d0bba48a2a31c61915d151862b186ad10e9517e1579208a52b18e494a545d846a481aa2dc5b30b5951662228604a8af1a3c37e5455816218e4129545383023feaa28c1c904ad513e37384b5239e51363a48884a80302c431c939689b7500426d544b82321abc96ec4b325b950d620280b10c72118aa10c54b18dd4ec61538344a46348c41a252bd829204a23d9c7b30cd93096206854c983316cc2c5428385064ec461b94211816306461681952896312ca218c250a7e49a260cd21325de20bc0ca85590ab6143c247872b184a4af460c542185064ec4a259421082214ec29a5421989630dc1418c2d096a065434b9443286a309429094211052306444e92e6a8971cac141544984fe0df2a23c075095d511615782eaa87722148f092e6a79b404c0c28f60a78f05140914283a78e) (ReplayFast.packedGroup 6 0x57a625b8524abcf0dac8e54843873a210aaf2c4110a61578e10a81c6abc316cc9bc55df8d6e0c72aeed4150e25576e0d987b29113158c44455d9828a0492aebc6850a5247441ae55d58df649fc9b0482190424d82ae9d3d725564ae2ae8c2a30d5e1d229ddc493080a18ac30586fb111a221444787fd25de1cec23193bb0a451de61018778ab9f151c39455cd82323f32ae5c14702515726446883f0c9d4b0e29c841d2585571e25c8500ab8b0f1c35f8500ab871adcadf52478ad6491aae0c3970ae956fe37a94b2ab7b478496855bb83da0c6aadcc5b50c4e4ae2adbc1191fdd56d638985e1068556ce146823eab631afc2d552b98c1e4ae23d9d4fd05461ecaad7d365104d210e2ba84270fef1fdc42155ad842e071aad5c6292a1d56a62e486e4ab4f20a44478702ab4b152425355a3876a1362ad0d36906f9567e37886bd2b3b0ab4343559b851a0df2accc2270685565e0d081eaab2b0e5c22a55938cf60ba241cc83910c956460a9958f81d6066aac6c79b10dd562e159810d05d5562630f844d08aa0d6407385d10b9e0202ac3c5b50ae9561633c86e4ab071adc19a9260ab034aa4389557f897250faa41c6f5290555f63838d34aaf7129c25780e109151b5e07f81010d971b5c3658686aaf30b0c0da5577824e55d608080ff0d0d55ce31f8272aae3009401080dd028a02ec0f18122aacb559439a509582924252ab7c5eb0bee1142ab6d4690ba5115e22b85f1089d10de22584370c0955ae15882b7067d55a615d823306b5559e2cb81d5077a1fb43c7524587520e9430f9244aacb1e140e982490175558e01780d30e69168e1fa84690c0a15ec21d83a689db168c27683ccaac317cc3018452aabf0b74088555d8d4216423b7c3ef0b4e494492283ca89131fb43b74483890612229a4c0470086402a3d3c63b0e510a4e3a187a705251de60228033033a4d240ea87850ef21cd42de81b6a497492c3bc555b81da12baaacc441095d555e07384acaaab01fc03d851aaaa70c8425754c180f65302aa8c00903a5553e0a9819aaa9b086414e554b87de0f3a9cac641272955262f585f708a5551e8e3819aaa8b01f40cd5543a4361f3c1bf5349806616e42da9348aa8301fc03b84acaa7f16d41cf553d81d20a74a9dc07b0335540e3059502aa730f6c3a2553780fe0a72a9ad1dd25c654ce30595318d1e1beaa96c2ad29f554a6360863f03d216b2a92c3850ca2548641f87d4aa3f1a7c38743218866110c3024319864219ec18c551d827603cc26b811aa9f315ec1d4524b8f0a07522d0c0db29f110be217909b2a3a0f4c2d0924b0a3610bc84d84e7213d0b9610b802524ce0b9484bc581038542562778124a0cf187c791c6990b1537ce269851a86030c2c18086868f031e043aa45a1885e1b7484d442f87c60f6484c90972a420384791842f2a3e5492217c3e3213254840738ed501c23c8c076907300ee0f7c84a83d9212e0e241f390a107a637c46f9841f085e10ec25283cb0b2616842d3860520ce54a4a96819d20ba54ae2c183a8aa5308ec82e858303460702a90d5291f860f7c84a83d9212e0e2402783e321320f9c850951d07a637c46f993070422085c10e821b20ce41748409073033a0bdca8d841f087a10bc21d8ed5047654ac791846d07961684a908604aa57016402f824f010a54ac0e9552587ce42841ef909507b2425c1c483d3074e160c82e857107c6426402f83cb0952164c2d380e701da419c76a9073033a093ca92552f88720e92a92c23b03aa54940db552d80b2017c127808503aa54ae050874f0f0d54a61ec909707a60f8c84c83df212a0e2484f846b09f60f22a8ed51d21360f8c84c83d300ea0f6484b951f0959548604a80bcaa3b017c1e9814902aa053c7e190811ef21464a8e952121320f5c1ee83e5212e425485092790786169c2c9906705ee0ea42b8858320ba0b0c0ce81b92a4f075ca92c7850ef11d9e3c08766aa43547436e9520aa470bdc0ce81d6aa43492ca8fc46b213d547628c83d32a3a426403a84acaa3b0f4c1eb83dd212e502c84a551b87120e92a8cc085016515fe2bf83a8aa2f1d3c04f5515811e036c05e4715a3c2486c38a55138fa21f3c90091e10e2954463418677063d543e376950b2a1b215c3e3889b0e29542e33086692a131c4ca83d2030685541610981c2aa074ab437d5501a5a65262a7fc215038153f61518327059153ee35b831aa60f00f498354f9811e02a2a7bc4b90a0953d69909352a9e7130c34354f1a44621e2a77d35f0ae953b63328342a9d707e40ec54e987c63a8aa73c21929a953961828128a9c71d0c41685c6a9c341ec8a385552285537e1158252a9bb023c05d527987d249e2a6dc19d036953661d4844ca9af0d641d19278a9ab098443ec0df05291c160ca838282b321f4382853f0a7a056469d944f9a7a32fc34686170df651ec44286a923c20a0ca4f94d682b31c1429f8159289e5354a678d12a9ab1a3437e888523c2214ca6a94210505533e0ca9442a89f1c1429f81590a7a1514a278ccf19ea18d42479463832a1c64908d2110ab5513e346944f28420a0c354946328f5513ea67889725f61bf20acc7050a7a14fc43e81591a9e33440ca944f0e7615642ad850f091e536468a53178dea08bc322931706b553662a28cf6a9af50845ba54d5a93e4bfc5b454cfa93e)))) (q (q (ReplayFast.packedGroup 6 0xb8488c81fb21f216047ee8e311c6a19e4938902b04d65bc2b54c2e1223208048658209225e00940fa941b0b92070aa0dc2e105664952170c02728360accb6f82e11f1a5bcc177952b2da10b86b6f941b05665b640fa80251c6238d407e82e12d521a1c87c85a503dd5b7e89780252db25b7cb7781f503fa43e435981eea8375b7cb6c81f5004a5bccb73912f040607f486590f90386506c0f756e7ade65b7cb6c81f5004a009c7188e350dc644a4b7396f503de43e40fb90cb2a56448cb7b96f9898e3e32b7bc6cd24cd5bd6b6c941aadcf07d401280271c6238d40e190cb03ee43e40f785a524ce3e3426396e6ade75b7cb6c80250cde1b64b77c1f5225e07f487c81ef24ee16aab6fc1f5004a5bbc897820321965b7c34c869b03855b7e0fa96d9004a5bbc89781fd21f207bc3598203219638c471a9267037e3e340fa96d9004a5bbc89781fd21f207bc35981eb0406432cb6f8e311c6a0b3c25e902b2de61b8489456f3ade60fa4b7656f38b023f740fa802705be0f2405b96f1830e3cd2b77d6d903ea00940138e311c6a1b3436c86e32dd6499c89490f91f1a07dc865952b2ddb131c89156df8dbe5b7ab75c5a703dd5b7e19e81f5004a44bc10181bf21955b66b6c90cb03ee5b7ab74c4472d823b9ab73d1232dcb0fd41d456d98d6e5b62b70c3ef07995b66b6c96e0adc711ec05e56e1a25e07f4b6fd0f906064482b6cc3351c6238d41728f8d03ea00940e185832da35b4489156d3830241c2b68c6e3246f131c894458183ea38c471a8581246e4464184830b21f207f40fb912f2da2432a91bc5812da638c471a81fb0402082487c90cb225e0c5cb6c458183ea160488c8147246e0cfab6ec01900220fc49a656db8fca0eec26981288b0308048658209225e38c471a81f5004a07ec87c81ef0b4a55d434d8580adb31604aba56d78db655d2b69c0f9246e03fc92a5237adb244bcb6981f51c6238d491b83090d8243e4b6881f7219548deb6981011c6238d491b90f903ee5b5c8655237828e5b6489796d301f203fc0fa8e311c6a1694b689236adb35b4c0808e311c6a080c10490cb22325b5e35982ceada707d401296d3225e07f410490f92cc24462b69ce311c6a5b4c34d9574adab02f479a56d381f203fc33786cd05d55b4608080252aea0b3c84b56cf83de43e2b66c18320555b2e26383a522455b261c483e907495b1e1f9851aad8b059489556c381a6109404f56c1810e027ab5fc6bb0a965a2ab5ec3d7076d5aee10e8080ad73054c06e819aad6f058477356b586125ace107833ead6355d409256af861e0c5434356ad87da0f22183c0f902490bf618382fd0d0d5aae10b923ead5307ec0fb911905ba432aa9cc0472a715a9e34d82af24b90b7e008801901010b3e16f82cf0d0d5a96aba9680ad470e2c1d356a190e621142cf569f888e0e92b4ec6b50d660f32168c11105a20b84343569b871249e41e496998c7a16b2048c09101261812b4bc3f7029213ac28d552b87ea54aab4ac20b2bf15a4e03b807f0152008c1d25691806e038c040568f88d211cc302568d87ee12bab45c6410e515a262a59486ad0f089c38a56858d520c9c9a187128f030e341d5426588ee11f4302425b84b6099430240a381461e04a6d568381ea0b0c085533784760282123c075266d08f611e85db048d16062c0926cad0305242758124acff1e340eb567d89ea0404092567b88f24e82b3cc47b0791488603c9220acef07b4b3ac021017559ce0fb819d037159c604a825b017d502e1f4847b2815489e0769226aa5f0fc4a97566f8a7e05eab36ce3106f63932b09c3352c2559ae025804d2a21208625a88209b1b03246c656698c9a37e2b33cd95027637eab32c751032e1d12b31c83f104d594e08192b4ac9f593c74983dd1d454db6b29936d1c31369e09f81371b4d598618481eeacbf036ca6e565d819e596e043809caa0b15a42b79504acb303640658d8cacaf39ac2aa8e6eacab0e747325653840607f47015651806a00cc707564f87ca0f84745564d884a47e2b25c0cf01ae35aab24c4470755591e01880351b41591616e9612ac873a8c2aa8eaa9c37386c72481f91c59386e10381fd1c35589e1f69626ac833a84b1fc64d1c8958f61eb8740ac2715a42b79612ac77486c3d456398ae637d26e0c04700863702b1bc6770d0215ac2b685070a0a11ac1e556359bfa58ce75085551d4d58c62b4856f042e070ab17c497073a3a2ab16c4712a2958ae2b4856d075158a64168742ac4f15ac2b684e707995896192837cac4710e41f883a6ac4338646d682c31cb9587e1f883a8ac3b0fc4073843d095d586e72e837b1c91381e70385731ca128f66fe8e5906f6391251ac5690ad628d451e85b5148958660f78272aab3039caac56178cee1a0c2b5856f00f60554b0ac1ed063d584e10a81c2ac2337ac6f282c31b29583e2b4856b2c1b01f403d85d2868b20ac9938344ac1703b425656098d3a1c3ab03d3532c0b4da41c056038d3649d2b00c389075157fe20b8486abfb55d409144ff89ee13fc34355fb841e07ba93ac14324e957e60d081beabef070c93682170b594ff62d893fd0b5557d62c8821706b12d4e24b849316a5526e359949b0d0d57ce77890e3047644b2af8c0e501da1142af7c6c90daa1a1aaf6c53d26094b0e34292c2abd7180c119823522f1) (q (ReplayFast.packedGroup 6 0x29a605e80bb08b20924ab34581ac52170a005c00b09a60bd403f807b0b02146c89447db87925a641e645818b0240aa367c0850d9d1606005912d09ae449401382f500fe134cb3c96f08017002c81581870b0238cc79a45c785ea01fc01384c72d96171c891478b80f601dc0cd46cf818e027a005d127001604bc09981351f1a44648948e351c621b3a3b6c61f0b15002e815800b0b030bd403b801f030e5b52005c4590016448c81582f500ee01fc00f80271c6238d40c38f35225a448405d847f2a71002e005902b00860b8407880350b021db491b811a8017002c7c696fb20e2034cb5b44c5870e5af2005c00b05ea01dc00f96dc801700c402182f505c2009c262877f001616043a3912307ca44bc1088217043a43e48659119033a0b0c0dc85712dc9002e81584c50fb61e2c22c80cd1e6a016417a807705c2007c84b80bb22424494124826b14d25af487c800b03a51316b7d90710eda506c06984c4aa7309a4922541b81e2046c22c8031205648de02182f500ee0b8400f8187212e3cd489280bb07ae5c24534c113077a5c1487c8a690b2e08748974581806a0f743a342f585ea03e48158fdd0b025b4a36dc459079115fe1f6808089db0f4c1f283d7225e44947188e3507ba0f8c89191290afe13b434346cf8d9e1b6c9335097830e425a2c0d6c505eb0bd4a9c81450b0244a47c684c7224648dc0238041224a3cd41f480dd05bd48de7c680f105ea160489496ef246e44bc1f382e1283600c43a3876502160b0401281bf21960b0c88c82f1224154e6a0d82f5246e44bc2c091292dde3e3483896cf224e5bb42aa83e700620b8400f80271c6238d4b71807907d24494a9c96a9100a126cb66841f224244b479a83ab0e4a02ec05e967b0e5a1914134861d0c095b8e895855520560f9c01882e1004e5b2cb68841f1dce021c04f87510eae54e44039125093611641e484fb22595b3e0ba8f8d0b0244a4b8396ecad43035c06480cf224e3cd4b168ee6a837031417a80190022506c040814520e2035c06480cf224e3cd4773962d2259506e062807d2836449c06b96a0a83701f400f941b1dce0314896962d1e6a0324b50c19b20e1506e06280c71e6a02f4719c47122591226263912322560fa4b6496d10872122477344c987d611b41e442f58b0244a47c696ed1fba48dc897858122520f9cb778f8d09920bd483883e71c661324021941a9c671324021803105c20fc489380d71c65506e89583e700620b8401396cb2da210e47739127019e38ce2aa85938e8e207c28a44c9808600c4170802709a6135c896912507d20f24b7f845908d61d1489388050a1e5b2c20f849a85eb0bd4262d41b1dcd0bd62c9912507d23f740219237225e160489483e72dde3e3401882e1004e0bd488c815105be031406e87411e6a1d3cb8142f5a24a0fa41f3803105c203c40138e331c5e132426296cb075215c417a91270b8f10e489542f58086034cab187430ed220b408d85c30b8e0bd417b82f90c4e5a822c9cfdd008648dc897858122520f9cb778f8d05c2009c2c9951d0ed244ac0b48ee72ac6449c1f884392d95164e7c69237225e5bbc2c091291fba010c1f3803105c2009417985932d9e3b9cb718f352e0e449c22e80cd077a5c263f68060ae0f009cb7ec3f1087a0e92b71c025246e44bc17985930b0244a41f396ef1f1a03c4b7e8a692dc60cfc1609515021611643af87e507795bf61799237075e009493b81ef0b5619ec33c8102ad9f009491b912f05e6164c7ee858122525bbc7c696cf03d65bf40638f352e0b09ac89056fd80865c141f3803105c2007c39a87e5077a1164b6ed6fd2da95b3e1798fdd008648dc897858122520f9cb778f8d00620b840788a692dc65b7419f91270582034c9d645938b26165cb67570580620b840138079018a038c06e95391dce3cd43a89703ad960214b80c41f013d5bfe1e4846b2cf2449c0668f34adb30384b6c56f588e2038405e45818b0241c4b7a8fdd2df7060481556f59c6238d40a49121225a13ac09483150da655d2b79c6d30d8e55d22c0d6ef246e44bc7c680190022054c2c091272dea3f74b7d91252de6020406e8f352dfb061c81556f387e65bcc89156fba25a0fb40a984e70a355bd60a996f5224a0fb4b7bc4ef0a355bd68159237225e160489381532dde3e3401882e10032004401396f322460fccb4880811dce031404395390ea2027c20f83a4ade7011c81583e500620b84a0d8ee7010e034c9ae96c2addf3e34097813b02723f7489496e7223116061fb8580adcf38c471a96d78d9e5b5ab71c14502a229a291bd2371f1a009c36e91292dbf131c891912b07ea5a7a91bd2371dcd5b6623680bca46f48dc7c6803105c2009c36e91290276131c891912b07ea0e9420f8439224e034c1f187410e9e027c043902aa46f010c91b8fdcada3131cb65844722455aa622c845d2da9506e0b4912aa46f00940138047008a48dc89290f902420fbc2d383cca46f011c02291252dd643e284bcf352dc644b22d2cfdd1c6238d436b458182a603ac16f448981a6449a189c11b09120eea172c45901790b861709119041244bc10090cb03f643e40fa80251c6238d42c082e50b4a07bc18991208b030b8488c8209225e080486581fb21f207d401280271c6238d47c6952b2246506c84b96a903de07b415c92370d96) (ReplayFast.packedGroup 6 0x483aba0c5912bea06fab9fc8490b3d44fe8a38f93098e44fab9ed2b92e77216443155938cde564ab9cc14702495cde2d98650ae6b1aa48f0921b0e2617849475733845a078c0d5438faa5247341f7933b071e14da962c6110d1615da159c68505664b1429c4f618c5a3d82b98d72f0a6614d4260841d00555cbe25f841b0a615c96b9286faae471824b91972d8f825c3ab95c629051a5a12b94c27f04464e6ab93c22b27265c96990928eae4706cc11395b2ae431bec442921b0d524a3c2f095dcae3f056c38c87170bc2177c3318526ae3b4734a94971b87de0f22987c287261d5c6637d87a510a55c5e90587a5293d5c5631b828723af475c38c571384460a04905939b0f362242b88d531264221e2b87c2a52b31554e0739552ab131a64ac4476f84221dbaa80c56b2a0151de37a9476a3d71ba48f554158c165052051c1f701450b460a682d0a93715aca4d53a58dea4e929d4c04f275147ce37691f28f971aa43e550f98c1643e27b0c60b1ec15a9e37a96a6ae1b14a498254d78c3e535aa85c5dd2a154f6e25a93daa7e31a449f851c98c5a4722b6ec6bb2db95a7601d969ca69b012c9a6568382725a0a99bc0d1266d5a6e1f4969aaaf30804abc419f8ace067ab69c1492da55c2e23893bcad530fbcb5441c3842e070a91bc365246d5c1e0a18306add70844b75569f87e65a7ab44c6bb2d11536e0fb94daac2f0524b0b555f829a557aa96c3352a5922263188888a9a71b04a695519818e5462b82c213038153960a394e4a913182ca4448778d4a21da12ec20d04b90d2e376834aae07086441e56cf81b65b3aacbc20b2b2d59c606f9670ac030fa4b0056ff87e658aa3d3c6b90f4d49be1f4926ea4af00ec92b47cb8f964a3a8f5c56323d64b42b7dc1851e7d5be614393852a6550f6159943ca82b505491456f78f925bc64148524addf568443c56eda64e224437e56e9882214f429a56e78baa176ca8456e38d8216c2b6fc2570bce1192b6ec63b0f4e13ec2d8534184324d02b6bc3a7004602a2b6ac213053d5b4e27881268edb0e943b683a8ada30f8c06c8734ad9f023ca8a864501755b3635f85aead97010c09a8744a8e706fca3981c0ad8b01e414f56b783fa15cc0ce81b684db08c413693aead53169c1e556a18c8a12120e1c58303855a7692b96950d420e8ab3dc5f90c06122ab39c2690c09582635a850a887b039c21e52278436489aac3c41f2d91559e10d8298aa7303ac257543d856200aa9a6c1452699506e37a943ca7630ac415992d2a46f1504a8f51b787fe109a87cc28d27ae425e95586529ec30a1c328427987d60f2a138c2790bf209c271ac62d04a538ce2e49528978f1874b0447e78be61c3a3b8c89f0e311d8e44b920127611b6e29a85370972154a365c77108a5113e22784530c3e58022e3d3650af10d5615a83548b471824ac344ed8972151c29844d99ec246f422e91b6898b0ed42da84d88913498cb3e8686877b13ec09242f5828e0c1409142e1874a5b241c58480801738c471a800b1fba0b84b79912885c30ef42698e3300163f7407c8f8d006240ac17a807f05c2009c24485c72d96143c893841f22565b4477380d32d821d443ab8745100e011c24d86db224912261ec84ed22490ef617a85a3225e084487c8045077a4494262912909da38cc0058fdd01f23e34018902b00fe0b8401384892dbe5b2c3a08ee7083e16963a796c08b470ef489284ed1c66002c7ee80f91f1a00c481582f500fe0b8401385a32252169489186cb041643e402284892d961d0420f912b0e9e5ba2365c5a52246168c89483bd224a13b4719800b1fba03e47c6803120560bd403f82e1004e432c24496cb083e44ac2238ee72d821d443b187452d06011488c820f21f116960058fdd0b4644a407c96f88b4716cc1de912500163f7407c8f8d05ea01fc0138e311c6a5b9c277911907920f34b4e863d2aea16b48f486990d36082c89190cb0ae60b0c5e344ed80163f7417a807b00fe13b489783e72dee44a2276c02700163f7408080ff09da449c07c8f8d098a171c89444c5801616921dec00b1fba03fc0808e311c6a0ef41ec83db22521b2c89743bda25a002c7ee80f91f1a38cc17a83bd21f2082c865820f223240acb41800b1fba03e47c6803105c2011c71987650e8e5a8484b9070877b011c719800b1fba03e47c6803105ea01ec03b82e1003e48dc79a80bd0176116412485a308e2449c26290cb042e44bc2cb83bd0fd61f943c6882d103a1cd40ec82f30b8a04a424c84eb0a2a44a2262d2371e6a0bd403b801f017a168c23891272836446422c8e3300163f7407c8f8d00fe03c401382c302161d7c3b287e50efe1314b3991230ae20ea22d1d41b223238cc0058fdd01f23e3481582f50fce085c865968305ea1f9c10b90cb00163f7407c8f8d2836446416192371e6a01dc00f80bd0176191422c83af00fe009c7188e350ebe1d943f2877f076e59cc1c38571224644841d38269081a168c24047e7a83648dc79a82f500ee007c05e8459039238cc0058fdd01f23e3417080f1004a44bc10f8597077a1f9c3f58761105a042c16085c30ae20712a0dd2371e6a007c17a80770176092405e845905c2085410e90cb225e0674ab35237a12e5b3483850978f160bd221ec43d015138ce0058fdd01f23e347188e35027604e489496d72231))) (q (ReplayFast.packedGroup 6 0x6226301853685df00ec01c82eeb10f18d41ff950e99ab124466a58858c86573ac41d2e3289162062a4968aab9f1aecae753d9a7b21c5abc3d78720e561fe1ae867b0e51531613f94c4a57f4afc90941bd837a06ec0f6587d82b6528c290587b9052484ac3cd867163209fc5ba57218a761c3ab73c875258e51ba336c6e90cd956d6b739720a53f183c94f51d3a622474aa85c4ab26c119b62f2866d10ea4c9c44c95b48bcb1794a8556edadda21e2c3bc6192bb961d61fa962aaf83158c20297c08f870d8c3e152f78de2190c97b5873882214f4276571daf321524b8e553780f254dac38c35f2bd961be392835cb0db480437682a50cd221ca811c6bd056a579c1b590232bad5f4e208853d287e4c4425f84c12fa61812c35d33328f961a6202815b0a4d619e14682871529619632095e6a7934f249c75863878a4ff2c30d3c928f9617e0ca8380ab2b026caca585d904e4e3a199c36306a90bae156810f06660baac2dc63b0b5561669cc8831258e5292c2bc2872ee561561f983acb0a720fc41a585190ca218c43792010f3a613e3ec8346b09b1a7430e8590b0970a1c3168652aed700f401d8590aabb5dacaae58498d761402c23c0a902e94fc625a93f0a5af0a1c31692d6b08b019401558438822114ac20c14d022160fe2d98bff2a52324abd6c61927ae09fc11197ad111960f690d970eb077048425e8102b0731b0c9d25837809e436427f8102b06b4c84b8752258dce0a9c3579224b0670accc18c5fb0d0d477e153868d23bd25b6346896cb05f1ad434d82af274a4faa159c2b1056560b65b981e91a5160aea1e8686860f1a6c15683352b060bb40878306b0531a34373982789665ea21c7d71d071e5cba334c5e50cd20d0ac12c4170a691d561988755013d477e25991deb0471cbc3a651a18c9a4682c10c11303920c8a401c3e51005607e35b869b066a1b92c0ec573073d5d36117835d05760af4ba685f7083a106cba5804d0055606e01b803902ed200e0698803013d606634c9740b02f1a6437255858ce65612c0ac3e50e89604e3228486b02308bc9f5c2af27d5603e11195b2b01b0f9410497668eab1efc3aa580b864e566ac04c6ad0b31601e59185b5164d60161908176b0071acc2d54255808a010412a5801a5de484aa55c39d29555ffe33a867b0dc95ff60c38f62afeb1a34bfa86fcaff718e442b51df8d5e477a939c33107ca49ca60bc62b182d5fe62d99528af73013402785b0868f0a1c31683472f72537abfbc6fb2feb48ac44257f380fe07b259acb3504fe2ababf8cb0f04fe2dbabf7c2af2f015fb60e8885e84a7060c28f85e704a5200e401849aafd706840f655c78d76571aacdd3d725c6566abf4c37b21395f9e30f8358afcb03d408557e3806200d4268458d8c3e1632a5bc2b506d652dcaf357e18d4251dabefc5b30dc95f760ad9788afb7056c9ee57d98ac61aac3a451c983924722bebc62b0ca15f5611391e6af53158cbd4400d8f1a0032b99c2b72e654e060ad977f26664f72408c02700524e023d8c8110f615f4e118822d00555f4624891b6aefb1a44306977d256d52ae26894ab020a5f3e04d8174af9b1bb415393530d5e488a323c39d0d221584200860d26ca1fd442b92b70c8e109aa48c69b29215f2e36482d0868f08ac1a357c9872e026c22b45758c2a15d2be3c37722411dde4088776af8b158c3188856af8712e434357c18c622162915d2ef243648aabdfc18106fd5ef601483a12e815eee15c802aaf73060c1c057b78c8a105c30257b583d20c6a91bc621246d5ecea948b26af630dec84957af8c8a1202bd6c79704855686ad0970eaf5716840bb57a98d5621d2a2dd27b107e094432881c928b55e9e11582872b420d0abd2c63b0d7216b2bd1c3f30749581e1469606af4354540bd579f851a0e02bcec22d03ca06aabcdc45707d2113abcbc2272f2d5e66321836f23955e5e25a815b0802149abcac48707fa215abc8c4210ca55576aae97910b155e4e1c6979187ea0e92663c60d0c12331aa8bd5170e815e3e07280a8af1b186c42b4b4198920a1c5a04f499fea06147a456fba10e5bec7f5578b898e41d2bc4c4b5080a149297cc62b25f15e1e79b81851fbd5e161b69783845e481a907d5eb25860d6a224c6a1241d10d621a84490c095e061b694c2aef31a441ce97792eff12d42008524aefb20e4328577b8e9220eabbcd5af0af11eae19394fd0f560df2bbbc38b07555dd61f983a88fcf1f9c1ad57738c5a1942bb8c5c92edf1acc2d6576d9e8e423c0c28ff2a41f187c1ac920f0b155dae0dd802a86ab0da41aa5747ae825d1c1d2576987160e92bb3c061100e126abb2c6990b9251c4ba7c58b0b1e0fa41c4861f07491eae3d587d0a2c34584ba78b2aaec70f942c05761829e04421e2c04f078a00aabafc20f03d95d762fb8538aeb7495c139827b042657d2bacc6090b6a56e441c94a6aeaf0524092557383d255ca8b4c21b053d4586146827f170d3e668b48f99098e4582baac29f04ed5d4e076829eaea30e4c26152fda5fa180c29a574f850e2a72ba6c6850a6d5d2e139931304f55d2692f928b0a155d1eba0807f07ea5d1a966d2cd03d95d1e0df858aa7cb183c121459f8c620ed49f2859eae8b1bac25a8872abeb037c14f55bb8d4200a41c6955d2bea0b64add5743abd64b0c1ae520f8376) (q (ReplayFast.packedGroup 6 0x4da49c352e3a7ae4b8c985598ba13a1c9485f51e78dce479acc4c3ef07954a562b092948fef184c3fb92b6b30f1844a779392b307660c22659858c225752cc1c17308a165fecbf92b6b303180c226597fa6be4fe2cbec24501a208facbdc0d901a6090a291d38f0956148a94ac615252965e61e08480b2ef18d431b8b44b11362249f55975a3c253b23fbc7f7236d532628794c88473179c11c5973a5a22b52a69d8e3078e50aca69812125a565c68ec8829240953b638c87170bc253b2c10d82109bd65be290866b246165b6a18880b901620c2aa2d1fd0e761f22a86c0792a891d56259950c832f033c0cb8754b2d712d41ce84d0b2d30e747fb516fa2de4372a86c50f09994fc6374863507fe54322e2c401096a184c1ce86e90ac2529c90993f1104e20949b287f510ae203495b842b084e18bc268820307ca034c09d85c48f7b1dfc3de59678226072440cc81909bd488e37482a724464a3acb2d2e732c7065490852b18c120e7495893f8a50f18241ce84012426125c94358bf8d5262facb0c6a523ed657e1408e34b2bb221ca1844db8966143c26d51e7a3ce4e3a2c4c4930e06221c2c444db8dda0a9c08c86af09b54aae95593c4a5634ac4be8527fa4fe1c0acadc5b531f1575625a95d4b2b3124cc2554ab896a52aa37fc1950dfd655e2a49954ab6b1aa4ada5883b1064f5acaac4170a71654e3058702a85f0654a175951832a4c8abdac6750cde5ed2ca7c195286165363d29496b2970654a13d427292d652684d953d226958a61538872a3af223441f8f609927182c648d85130ad323e25b815b0a49175e35785d6990306cca534239847210aa2e2d6290b892b566408c8f1922324c3148ad5032a475aa20c1952881651e24b92189923650c3958c90a94f484cad794a6b28b14f4906594399020654a4b88910fb22b54bcf8c8eb2831904240593f87da0f328fec19523f964f614392f8b2771ad43725939a5f64f129dfc6170cc619649df93b4b26f1a3c9dd593581d20a7a8ebc28d23ad4aae955984aad770fe4b5d5933851a4be2c98c48f0b1164be11694cab25b0a8c34a8872b25715048ce5929850e0e02c93c71927aa225ac92c1a7063d648e0d6929ab24318a438c591fa5f61c0ab7cc3272df164762a78480b2371ac439459198252048c35a9574b22f0fcc01e804901be4d02ba3c02300425d1ac8ac8810a7e4742c6ad20b03666354445542d845e50b2c89c4b726c16446962935f2725643e0d685b3253564369ae965cb21720fc3e358ff8802215ac0ed29b2d2a16b2be0d20125f64a3c2ed86faa49707dc92557bd8dd65f02a42c69129095ede1f0981cae3b625cb8e55658c3e5ef2a65c6f32f6d51d63799474a94f1a44a6552b78d224ada663c60b198d51be30a94a6910314fc1b1835b0cea63fc4405461808a5592534c1fd14d117a6a3085e88baf12d4a3786fb0bae1764c57585b8d72616ac84c48d08a5635e30c98d6b20f124c8c85905ab2e5d3a26ec04700861372c81c61d2ed546de1ce91b6b2031f041a151b7891e46dac7fc5f10e1d63f64188556b1f718ac249864eb1f3189c32755fda6521e8a92fc6f10d761a1c285925f029257f2c7bc3970b664f2ac7ac0bd04e963ce900937ca5f3183497c58e38d7e638ac78c389074d528690092c72941199e33393b4b1df124c32958ed892e183432958eb8c52193ac74c60d15d55286a508524b17f0a9c37684b5317d3286249849719415c7e24b8ba8aa17542c2915203823233fa411c82324065c7ac73c60304e9492e0ce924b037163963e79386b1c70f1c28558e18926155aadac2a72b6905fe16e817eb1bf0ebc22f555d814e104c22941438286049a350c6a12ab963761118281048151d62b59474a81b1afca0658db854e0d22bf0c2af2fc1633e00c98ceb1b303fc0955321a6420d0ac6bd35326434c8437d58d58f5a0b22c69c3c50b61634630586fab19f019c08854338c4250cac66c60d05025e44120544d8ac251349c958cb87820e52c64c2bd2411618e35f9862a81b0d64b64940ca8eb12e4a3a56bdae125af2c63c2270f95631625a84b319f5630e1ff864f283a117aa37c88b110a21d4977946eae7f55d40954819ae7e2062c60c6292829571e2a395c6b17f4cc4b7388990bba21d2bc6c22710c24c841a1548387fe5e3234fc69f06c2520ac5ec62925655b9e375871311325b9c44b58bb8a764832c5cd257063d4dd63048281294e4dd49cd58b78366529c42082caae431884b90563b854a089c0d983492c760b2ac5ac027004a5d1aa84c63704565422c59c637257d547e1b2951eb163183c3068ae2b15f21d4412851eb15b180c13b5451822649eca28831eb15702ac13d58a9a43620eac53d2012e1d5fee31c83ff10b1479ebfd8826850b056c8f387c9264e20a44488284aff71014bfd55e58a7a5792c52c1e30635628e34297bb083614e21d0c3a10729628620e8538ae97078cba545238c6a1c4a142c2850a45627e2298c9eb0530a94c1441bd8d4206f417644ed882213b293fd27f28f962763048856b137037405e5899998233a42488d3ab12b62545d758978a8e5e62bddc2b72f7562565ee84911775624e35d8686b1235a1c3c858878c36621a7ccc03d00723e62aaed76b2ab90b4e1698686b11f4804334885aa8cf088c13f9466b11b12e4c45c5470a71) (ReplayFast.packedGroup 6 0x15acb078e2d0dbe1b8419a872d316e57c472e806500da01e443880eb2cda125cb1f85412c5d397603c872d1cba03b4cf899f49cbb58d42b4856d0a820ea472e962fb3ee2bb272ec5692c5e125c72e8df8b3ef15a42b58ccd19925d645dc55f1b16e38b436f8337053e48ccaf8828d33eb4e7c0ca8e00abe33924af88de89b2f365c2638e38b3e30a34718870b1c8959b67518e3f051a4e7ab1fd63f1d5d583e6998d3917c25d6458e4e3782d21132716c72d33e21c2c71b966d1c5a67b4b07819b1bdd67c67168e37147a67b4b07819ab3db15a42b599e980f201dc2e95807892e2c72b26c6272ba5586e19887bd29b538de2b585691c5a086cb6293629c5b62dc33b86710dca38b471b95f18ad215ac72e85b5032a34e272ec1951a6538dec5b86770ce21b94cf4872d1c5a5bfc2fd86830ad217b471b8297238e4cac6f28df50ae634cc72e831b041a0a7c07695f133e237e272ec56b0ad2350c28685fb0d0215bc12e83691bce32342cb98591bee37bc69296270e1614c271bd8b70cee19c437299e90e5a38b49cf828d2dfe397471b539f8ad215acc034e5d8a1a17d42b48de91c0a38e4b5c8573273e34cc64698591c62349438593109c6f1cb48b08e370bfa1a0c1bb836306b538b6cf48e5d1c3267b47168e0102a64cac72491611b2639240658041040217d42fe827704ea0c440cd8dcb00f203ac07181332c563a8c6b98e932c9e08ecb264e2d9cba67a470c820105e619dc341856b0ade04f4b0d82971d0e092412e831f1c5a06740e987850f720cc416092752c4167b6cf696b933e7586c70059edb3da0a5acf8c497199167be1b18ad4b3d315a42b781c50ad215bcb8299e8b3db19dc341826104be0c6acf4c5690ade070433898fd05d601dc0cd99e1acda37bacefc5690ade5c12b20d6411d5d59a670096691bd1651e34185fd06b562dec5b8c97328e2fac2fe86830e5a0d841ad59db83662caaca3d8b7192e1cb416085691a8e15bc59581c503660d8c70558b7b16e1cb416085691a8e17ec340856f165607140d98e0b0e1614dcca38dceb203089c152837b32024e6ac5bcbeb316e63f61b2872cb16f63f4c5b85691a8e19c4c7e86770dca1cb4a1996ff2cab595466859d99c2e15cc74759b58bf615a42f6856d07e2658622983aab21b37d46b38ddb019e04dcc86594782b634b2c7ec3250ad2351c19a8beb0d260a9459581b3059260f6c1e87a8b16f16cc2b48d470ade2caccd2861529222fac349938d054a0414c5b58d39c9e38dc1bd8df0ac1318f41e396e2ab7b0fdc256537584464dd29a2c3f726894efe13f828d12353d8e1fa82e099970b6c19f49a3af76332a423d3c1108e2222031c063132126368e08f6308ba46e2031c06333be268a274c04f00964efa031c063009e012c274898d33ce4efe25c9608a5471aec25c99ce97cb105ccda49898c82103424544e989d225fc031804f009214344c4898309061034246848b0aae190431e882f2b7a26a24c4c0630a1a676c202804f009620c441792c723c24d844348be5096226244d486bb0a1513a6031804f0092143495184831306123c27452a38a1a1234274d9eb31f9018e286899133b2260ccf089a333d22634cb0897f277e018c32099471351018e286899133b2260ccf089a333d22634cb0897f009a006400b806300364a8c9fc888525de4edc4c4854b09d2634ccb989a8b3d74b1c97d93b50cba4f12cb0c04f00921034cb08485091a155c9ea8830b2c3190431e89a932c22b52cf4d9d91306019c03599e8ab7b56f456a59478c4a1c4cca3899eb3d3151428d59e780d6019c28d59e58336678e0ca8fcab3c32644cefc04f009a143436e86c70e5616bc4d48ad533bb1a94a2059d99322019c035850d0a3667642ab8831105e4b1c8f0938f131a151c97389a8b3b7155ccecc493133d675e1da8ad4b3ab061485799d388ba42dace8c3ed07ee1202b55c2873326612a776c03b2d553b867708ef31dda0c0c10781eab39f012c027850aa5b31a3496c59cd93de27b401552d993964b6453357498cf65d22ce5c6b52f85672636182b70d0d671e34c85c93209620e19398831631671612d91d4a8cb03e4a32457f809e15face1d88d0bee573ac55c195217945ee0e498aa9f3f45ec7cf84c723096706c538896b37f21e43e09728b37b06548ee5869845661a2128c63304a166ee11388938c6e224a8f5c62f044e186c8f559b9a8ba02eacdbc1831ea166d6320848ab3671034c0959b187d60f32cd7c65f0df54a4e3559292b0571a6c37985fb083a60aac18c6f3306214e2c19c69b0de612e42a386bb30666232cd6c4b30d4e19b2cd5d3110de614cc29b8417083610742a997bb0d7a1a1acd4d7073171665e0f396e2b13b12fc26085f1332d10b62b0989c885310b42ec8428aa0f21e4c8598569127224ccd4865f2a0d66a63898659112547fe414889d10564c9ca764251a3fe07449b88250b34f1a6cacb81eb041e0ba2cd2c2170381668e15d823306b96686087819ab33f3d0c84581851fdd4a4e318929298331c2460c8650b33b1eb4a7e57c38de65f0accdc84708c909c68e681e908f609c2cccc69b007600e41765997883a10443505995892e1834c2559058d7218ecc82985ab32754841c05905b20a16b2cc8c119106d663e0ad8c62adbf18e405896deb2df056ccb7598da6a6))))) (q (q (q (ReplayFast.packedGroup 6 0x376a73dc5690ade08eca7f4e1f9cf6387c6fa4e7b9cf653ae6c393e38306376a9d6c5fb0bda05cc22685a09cf70864a6a8e7a9c3f39940b58e8e988f3a2c06680d301ae361c6b38e1f1be905560aa82dfb3f60c0c73d415582aa359c01b8e2105be36fc09799ff006201146238741020a1a043418e7b27c638e40658d870092023cb294c478ad615b41e987bd0eb61b8c74983db1d120f2c2358e908eb70f4c33b86830cfa15ac3388c471d19055671082df1b7e04bccff8045006219dc341867d0ad619c49d6875b00fa05540a88e8d1bea033c3a087bd188f0f64b1b8c46a75b03143a087bd01c203acb2847bdb4423a2a3adc2df2ace36fa16fd4eb0eb6051c73d95470f7a38e49d6963d1ace0b7c6c382610176007c091563d8f7a5c0c71c42df8eb639ecaa387bd1c720b7c1e9814729d638840228031018e04a428b8e8d0276686a16fd3ad04320b7a9d6c56b0ada01e406f80ed01ca361c7458d672a32116422e99f68f7b051c7108045006217d42fe856b0ada09f40fc87bd04ea591c9d68079016e037407083cb1bea3a2c74481372c794eb60a396471c4207e40228031343a37d409b93ad0e8168760a3819aac8f031406a819b1be91ef63de80c501a2032c6b394dd1b0d4eb69d696468f7b388401886df1d264eb4d0e87bcaa8f051ca758e21008a00c412495471c7207e41278d870246007c05d80c501ba03846fa8e8b026e1d04d10c3e32c9e1b8c74655478492086471080310dbe551c370829d1d263a34062813b0f79687e3269646b43b04ec3708e8cb43767fc3a054eba9d60c1473d54ffa9fe383acffc1fd2c8f1b7c749551d9c1e677c71c54eb85e6388402287870ed600c433b86830cfa15ac3388dbf064604bc079811b09a64f8c71c81f92a3a559c03c80c52c8e4ea43a08d871d12093c1d894eaaca3361c0c28df4aa3b04bc079811b09a619dc341867d0ad619c403e815527523a34a8e8e88ac8f19dc341867d0ad619c403c80c501c24ea4b238740aacf066c6fa81811bb54f8e10c93e329aa361a9f1c185248337d48f8c15126551ef602281fd0e81074e0e991f1265506d619887bd036947c619286770ce2054c37241d381d2074c124956683a7074c096813d265637d20e9d1f103a649040fd99df008a383cb28819d27c5074e0e982f305ee51946df52418ad215ac1e993631d26593c1ed80ed1d12490474856479d160f5c74441d3864a677c0e982f71b7e3684707819d0ce204e4b2381fb008a19dc8f895470e6a1e140ea91691d26165c74499ff07da1b92cffc56b0ada0f3427d8e90aa8f15a42b583d3275a4d8c74953ad87a667fc1ed87b9ac723a220e9cda1027207ec707819d0586074c3c287b906614e7e07993aca3e347c471c939f1bea0314aa35a19a6aa39ea9cfc0c91cf6361c9aac261052d4b1613094dca3e303540688df51c9f359c71bc1671cc9387e2fd85ed1c6e1682702c37b1c71311e9d48e889733032406a8d7e964b18a43178b2490e34d540c081831ae9000e43885691c9e310c5cc8c4d000616cc345856b188e2b1cb268c4a9733387c43880031c9e15a4621856f158e66948b491f1173238128f8ce4f10e22b1c1468c4a800721c42b58e4f188e15a462180030b6a312a001c8711c9e15a46218e8723e231345638e79000638645ccc1b306ca2e62001c5690ade677c0e2836100060dca8f8c8711c9e15a46218e79272622349b292c5035a6864438856918864e7c34186712c4247c45cc5a1982e23abad0bc56b0ade08340f759ed82a64caaca3d99912ad4d566d881871af1000e2fe85f50ad6000c9aa58d386ea634a727ce4f0e594fde11393209c9f387c1b2939f328e393c70f887127ed45a6cf69168b28f387c2b59947064e2f9aca3c569064e0d8cca35a158ad615bcd09c21103dd387e70f8e60b28f2e9c5598be326a61f1c5f5883f2b71387eca3887106e936f67278e1f05ee36f2d08c37504f5683603e807f067d4e7e396939f10e2683403e807f067e683e2b4856d246e0eaad05da0b1d296826d048df6b41b58ac9cf54e9a9d20f9c1f28e9ea9d353a475556238ad215b4b115a0b9d46165c7135a099bce165c7005a07883e0eaad02c56f0ad20702cffc3e107ce3a32665c14d199567ee2b5856f2bf567de1e58e88b16f15a42b794feacaf359cb2acd6d098e35529cfc56f0ad253fc2f686712caa67dcc5b86e10e5a1c3c9cf828d33fe39942b481651c1638c46f785733406595c69958b7b16e67decfb99f98e161cb2cfbc72d0dbe3abc1b286e12caa17ec2f6939f051a67ec22a99f733f23914d01c2192ea567eeb81816d1b2d595636f85690e5a595470c99fb33b559562b48d4733b21cb42b48d470ce21c2ca199654b40357c470059ff9cde3994cfec4c71b39365e6cb8e42b3b7351cced8bea85bf051c16f82f4b15351bcc54970eb3f70d9473c59f99ade3a842128e8eb3eb150422a59f19ac639942128e6ab16f1b7c73c58459ab237a411d8de49bab15bc2b6806d308936be6e98dd506f637326bbcdaf1aee06146e64dcf842207b26abcdcf1ba608ec6ab566d8e761572b1cc56b0ada13bc1e64e039c0615cc710562f87e258aa9c2d3852725583ea618366aa2319dc341856b0ade0c7412e9510abe358e46f24e5d86ba0d9a716c13f0b250b2615282c890e338b419a98b70ad2) (ReplayFast.packedGroup 6 0x590c09f94e90ad215b474e80471b1e35cc017874100c21d3c403962b075601e420f809f0d9e126c04182e51b25363e0aa849f1aff15a42b69648988f311c0aa4d5b8ad215ac2e94bbd843a4c1a51acd5b2c8a357a24fc1550ad215b4b7281552c5e127a2dbc0d5019e357224fc25d177a363471c81551be26814a7496331c1e127c6c98eab1c323924020813f006607fc3a3881f0a2a3a1c0c284d329ca372a24fc5f50bda383c0aa8df1340a2ef412e8d8d29d258cc2fd85690ad628d4988962b07d212147108d7f1a6a34bc52085b71c46363c708948f2a3e127a6c7c45d076a38b46c74e239d2a3a7c1da8e2c9aff36342b58d7f1d2a3a7c70a8e3f027e00cc1018593051a0ed458b4d7f8c9a35fc22e8e3a9c4315a42b58ce319ca16d46734e0f82aa37c4b62962a977b055401e80492c562ef495a808f3369379602380451c452ef60aa962b177a38e46f880790d021a0c2f686710e5a1c3cd07829f341a383c08185fb0ad217b42b68de49c1f007c2fa85fd05e20c2413980ba977b38e40aa8c47009258ac03c803d1be217d434085fd0d0615bc2b68bbd011e00ac70787250176388414f827333f60c240814e2184ba05545de80490ada15bc01e808f005658ccb1580791be26814086829f1c41127e12e96330ad234bc68e849f1a7538862b48ea11c2e58fca474e0f8bea17ec2409514977b2ef40aa449f8d160974b199985330e3a847538e991c2e3914b1f813f0066080c24f4df5a9121c0a6dfcdbf02a937c603f962a9bcb05b4cb04d8d81ae36326edc6770d0615ac2b781ed03de09ac18e4bbdac5e376a12ecdf504ba05542b4856d1af25b94b178e01177a37941018033009200f42b5856f1bf20f9471096ff1bf637c46f48e0f01b2393c3be96cb1b6203e495a808f308a394410796609ca3379ca6d82c124e9393e6e687511bfa15a42b696490756356420f8087266d37c6b7f86770ce21b9471080490ada15bc01e8df91be2034c6ac808f005603e46d896ff1bf62ef46f2875b1bce067406f8e0107ca086492c83e91bee135c5344df1977a37943ad8de7033a037c71096ff1bf638046fc83e5040600cc024803d0ade15b47278d59011e00ac07c8db1026a518417b8df11bd60984aa64e4f9bce01146e68e011bf20f946f28203006615a42b680871c9e1d043a797010755393eb7f8dfb028204d46f58db124ea0b6c6f74e219c0237e41f28d951c9e35640698e211ca204e409d8deb322e37ea728cbbd1bca1d6c6f380451c02080c01985690ada1d043a78dcd340e5b02710cdf91c9e35640698e0107ca2ef46f28203006659a4c2288e51ab236546e6965b0ea21d1409d8e209c9f15b42b483ab088e37f2710d6ff1bf5383e33b86710a1a1b925ded8b71c9d09760aa825d1bea15ac22c926f1bee1174710425d82aa15a412e8df52c0237da12ec1551c1e3884b17825d02c205946ed425db0ea58bc75183db075e39fc6d285fb0bea02ac24286830ad615bc3388e5104ba682c8f88e5733be385417682c3177939460188ea3008202ac71f9659040e5bfc74f813b0e8a1d442b4856d07563a8420f84470d9e35aa727d6ff1c7319dc33886e49c6f15a42b593629c4358bc6fc4e1f861267ea707c15507ae37d46fe9875091a03342b4856d2c560eac20f84471ab2021404f874d0eae1d6440380b3093a0924a9b96689beb37d40aa4e05896613426fad50d2c55376e2fd85690bda15b4cb04dbf8ad215b41d54da18e4a15426c3c6110d161be2623c5692c011ee61f6963882ab05546d08e8f02e239923afc04b009e141a16fc04928d5074e2b5856d336105560e981551ca20814100951c83a7074c0aa8e5102720b7c6df80f30f72042c623875e8f73055472885690ade0b0470f475f81e6010c74581551ca204e4018856b0ada1d7c3b287690e8e0f4cb2783d71d120f34269811b05e60bdcd0a8e2085bf0b7c3b281551ca204e42b4856f0f72383c6ed80f502160b040e247b985be1d940aa8e512d06376a16fc1d3188e0b7a3adc20d04be4b2a16fc1d31d160b7c0aa8e51027200c433b86710e8e011c744875b07da0fbc372475b8062074c74582df02aa394409c87470082361c0238e890ad615b41e5847b1d211d4e0b999e085bf0f4c1f183d70f723a320e9c1551ca204e408280310d0619c416f8ddb01ea074c16082ed0216677c3b28e390ea6361c02080cb0e8e0dec6fa80eb0336054c0a2875a8ea7055408286830ce2074c17699df1c7239442b4856f01c20dec6fa819b00f607020e9c1551ca2074c6fa8e053432361c0e993e31be9074e0aa8e5101d61d4c0e98e21342e54446b3c14503351d4e7498e0f1bb603d40aa8e510272393c08587650ea638e471b8d67047639ea749c5690ade071273dc08701a20272727c1551ca215a42b78e1f8586071470747bd84920a5a16fc5690ad607d41048e9307f2174a0aac1550e9e376c3de8d671c3e0b7c71c4e1f81a239ecb2d42dfa482376c3de8d6705be05543a7965d1cf6680c71c47bd9c6e37d46ed94ff05be58b474842df80620b7c7108045188e387c71c81f91c9e37d409b94eb0492093c6c3965f1c9e0b7c7108e1f1c7207e402287bd0062359c73d990ca9d73a2cd0f87bd052639ec7328d670bf617b4cc185a129d553fe0c18d869c9f387c71c8155188e1d3c7278e7b2cb6)) (q (ReplayFast.packedGroup 6 0x29f42bd8a6100da00ec01e80730a82275c2578a4f073a125c87749f5845e22023c1cd6d12ae2a0c4798a7314c21e0c51681b30c321a54037806d007200dc01d803d00e61bec446936523f652144eb853d08ae3e1c25684c7328a146c879478391e618643738695096a1bec446888526ca4bbca3785b3271e27d43c18d71295225ec50882a30d5e5132539c95711e61a5401d803d0d32163c53e85b30b9259345394d718b6654a43c14d6da6de25ec6b88d6d150535d620684ac9ae329f42bd8a6100da00f40388365246e275c479829f073a0a348914d6d8d1a23ccc6b938b134935a61b093889acb04f47cb4d5d92ae0ab4ca344db8d7653da265c119007200f42878dc31eda400c26584da9aab40842638f6e9a130ed49444c3d86ce05d252dc9930af6268252bc9670af625da4e6c6110c322362472c06d001e236e2a480bc90fb18649fb48598ac221643c8939a90870f2c285477d8c3e1df23c1ca7d0b6a29ca3bec6992ed51d5e361869b055a5f0a2d4c39d23f515ee34e990289431a6c15682ee8143013402486030bee09ea003c0d104765adc3c1877d0f9a1d44bdb800701410ede1c380610fda37cc1db443b808a01049a48fd91e2216a43ab8a571d8e15ec30f925717323f4c80b849f1fca08ec47288db094215cc808843b200d15ee0208f11269215ec808831381c20c4a2bdca571d8e4d242bd9017094227344218c3c8af7296c52b8ec70eae16a40208f11008a3f64108857b0afa401c7e98425118208ec43e8fe4987b295c7639349139a1094a8d900694b7295c76380451fb24d2492b8b991fa6405c2508a5b139a15cc42198f1200d2e6610883ef0b4e174a52bc0411e221d5cb2f484387d60fa48088425200d1d9e1f498f08eaf01147ec80410eae3c422d4c0411e2201147ec85a90eaf09ac7ff45a980823c442d480e12022036c76380df1fca01dc0228fd926921d5c0f895970b4e3f4c80b823b094223923abc0411e2216a406e8fcd01be3f940228fd91ffe0c0c1bd8fea8b53010478880451fb24d246e48dc70eae16a423e91d4894312843268fe48b5302fc0118021012a025c2d497f307951d5e0208f11008a3f649a48dc91b8e099c1368265017912860228fd900823c4412f849f841a21f2189c3eb08da12a216fd57904f31d9cb4141d385863e8a0a5d4a915a9015e309884280130b9400480571b62059c6dd405988d609e202bc00900ae0b940b0816d1bdd015e00482e50d021a0c081805700b21a043418103001205a40a581871bc1052e02b81671b0901664388dcc80ab37ec02a8d9480af00dc2b7856d05bd0156263815480130b940aa83970eae034424f80091bd239140b28d968013052c24f8a5703a60b940628155072e15a42b584a1187a00241799a17246636c46fd8e01341237dc26b8b98801330f43ab80c705ca0314004875b246635e2004cc3d0296128424f8a5703a60b9402a805900ae03140aa8d09246637ec6f39a091bee0e1c26b83bb06261fac004967e9a1330f417280c5246636c261ec14b0942127c71c4a578cee1a0452b85068297127c3ab80d305ca03140aa8df91d3e066c0a584c71b49127e61e875701a60b946fc8153093d30f6062954f1879311e0aa83970ae6380c70382f71b6530f61fb8757018e0b940628d79187a11c42564c3d85ca37fa5cccd0933be57c252bc3eb2c6d1d5e3ab82e51ab2295c0aa839702a6595a52bc2e5093e356251ad65502a91d5e1728d590296127e062819a85cb127c06782e50192354cb258d6504c25c2c6b8449f81ae127c1728d8d018a4b1473f449f893e0b94367c4a1340638e224fc0c9093e1b3c6c4815505ca12846c9856f0ad25c146bd8573006e03142b583f7146a35d43ab8d7d0b2e295c9a095111b020bdc61e4a358192127cb4b8d90900f016402b882d0b851d5e0269a1726825442367c0c9093e09e42358d908b6f11b413c449f811e0b9424f931284f315ac2b68278893f023c238849e8b4b098405d449f85ca031424f44a187f238da24fc0bb04c23a0a1d5c387076d0b9606a8b990b6e035c71f962d1c8d097616085690ade0b0c0e28e1482ab0554b7f815530ea0b941d581fd1c72097424f82e50756080c71c99fb0606584c706449f893e36d40c08dd0893f387c70d8e1f33be4db21d5c2e503ea38e42b4856f03824db4cfd83031d0d0b960aa849f2c4653a412e85690ada0b9474f8eab01ae1694b24962b075635b403c807f083e377cb608757100e1284326829f1c8516960aa85692c0238e41928d8f146a0b946b6825d02aa127cb118e9f01ae53a46b98dbf083e377cb3296c085cb0974172819904ba0b942aa8e3902aa127cb1194e9188e35cc09f83250ad215b4b2483ab1bba28d46b5841f093716943a042e582aa15a42b69a0702aa127cb11825d0ad215b4367849f02aa588ca748e3905ca311c24d8d7304ba04fc1928d5d146a35543a080610e9e201cb6096232c56377403c807f0942193414f8dd29aab35cc12e813f064a28d403088071aa935766bf81549aab0554b118d6b1ad2128422e864d1aa6357406f8219053d126e6b9825d027e0c940aa96230ad215b41d584472c9628d43a080610e9e201c24d8d6b2d82377251ac031006600bc51a8d549ae7379470f8dc08d9f5924b2542e582aa15a4b00825d02aa127cb118ea301ae) (q (ReplayFast.packedGroup 6 0x35b490688bf118a0e74be8494b91c235a445b936f11622c942bd88d90d2262fc26548e1899627fc2b086911296281c50c88ad11d6238445886a9054614fc4669745112e4b7c47148e1929622b44ff8691099601b40078071053e238c6bc88b7054a6484cd68897119248041a182211ae2238431f81e925d263d26b8c94b11c6132c6bc88b73242225c4ff8a1911d6281c34885610d4a35c26bcc94b14320ccc4754d71915a0a94ba28b258a7e233252ad3430e3128664ff894b272622148f084cb3242238a503c9ff1296281c50c8a55099622b447185b52a662384442952923c24b7c4584a198c221a44265997f0df6223441f8037007a286252ac6110d22132c01b803d0b6665fc37d888d107e286645f8457091a63ac4714a178c521942503c94b115a252c4758a190b66281c4a589ff0d2201b4038829f11c6182452a8a1711a529564a5806f00e20cfc45883270dba3e6250bc4cb142e22dc1529921335a226c464883f25d263ec4624a198d2e281c359894b13fe01bc0368037007a01c40399529067e1b9428d94a9095a115c47188b1117e234c193839d092e457a503c94b11c2132c317894b13fe00dc01e92d111364d9441f88e30c1216d495b864f091a115c45f494b929627fc0d9895100da01c414f81b30d22132c503896f29fa214c8f087a8940f281c4308a770996286453392d133820ccc4cd4a19aa5216cca37883b24365c3c4cd8a17845e0da4ab94a0783661a44265888d111622149b287ad23c251bca7e85b31ae12546265871100da00ec038828d053e432ccfc90d2929727fc03680711296254414f894d051a281c49786210a8201b401b803d00e6115c22a8d8d2295281e4a6806d007a01cc20f839d127e12bc24b913c929727fc4a6869127ae22148f0888d107e132c31495b92ba64b7c4a585b32a52249a4ffc4cb007600f44ff89450af61a642c78951129a16cc456868d0c52574a4ffc9ff11b21a54265803b007a15ec34c858f0b22172430388e111d62c9435295dc93ff132c01d803d140e286443191e113fe15ec34c858f0b9229b43528d7c93ff281c52e8a1910ca4804b87899313fe27d450b49ff940e297450c8865258e12d44ff93b51326270c3108dbe9433281c265806f00da01c40398d9314ba36cc3778d97138635b450c89ff132635e46df8829113a4b4452a924725ce279a6dfc06f00e601c40368d6d143212d401b803d271e147c4f383fd262e1c2c22a49ff899612d434a82a5317e47fccd6866d12ce4e3c4ff86a513ce4ba452a4d97940e364c30d8d969b67181c31089c31b2f132c52c8629051a194c24b8a329b27132c01d803d0af61a642c78a771b2316cc6c74a07807600f4905888d107e281c34c85910c3e3642503d20b110a4784446883f09962964b958d8f12ce16cc5034d918dee132c01d803d0c461a642c785c90b664b646c7c6292571363623384ac9b0b482c9af91fa9b03089c9114d7f8d2217126bec4cb0e2635ee3148a769af3004c01e85f3045e60644c94d7590a6132a6b8c96f2a524b445334d6d8c4200dc01e8d6c92570d8c4954d6d882214ec22a4a7386ca0b9a51dc4c7235d288602193ce942706ccc8846638cc64a82508c4972b91281ea9492d114a927ee6ba845493f315849ab49e1a65e4eda4eec6070c22182cbb58a589273060c7a648e5830e3f323c1d01b0e4a40922ebd01b264a3f0a265c4cb0f05157ead3996e8997175c26586b10e5623944c7855f13412396321948706da239449c455f80de00444ee9799290e048c4cd819532a6223c39d9431130a12e426d95e50a1a25f424b855e93bb190c47285470e4a525c447873b1272653c4c2493980da01c41179754899701bc03685d7033601cc395893913c2132c4fc88e50a8e152439284ad13b927e626589f9292e223c448873b0fb20654a188381140e0a3446449f980de004409184db0a1a652a265c06f0022048c395806d033600ec01e8a77032a132c2a384b909b6579436e86d32d1a27442c7849714ba0e7485244cb80de01cc28d84ca93c301bc036819b002a01ccbcc836f312e23942a483c9095a27744f089f093bb01cc00a83c9287227744f0c195260124e600a8a431492182c34686fb111624e49b798972e3a24fc4fd9829147524e6346896531ae234a265c97709962832290c3450a41175e39589391426290c52486eb0d1a634444292ef24564e3c4c789e32d1227ecbc094210542175c4b2493980de01b40cd872b007200f450889e11272288453b819526464fb45398a0692731cac50889e100de01b40cd8039007a24e45149953032a223c39d94310ab227e4539c54b1efe131c855493980de01b40cd8039007a01c40398939032a23ac14f828d1eea48ec83a96bf098e146c83c493980de01b40cd981b0a8600e401b8175096a654c44292ef0a3e0ff42f3888d0f2e4f54418806d007a01c40ca922b2862156c24699830c3e0a7c49c854b2d1241f414688b69273261446489ff2fde0a349cd893893c3190c036800f00e202f44f089f113da654c442922b130208bc1b69754942300ec01e8a1109261cdc5148a4f8e7e4e3a39bc4930e6e654a516c68d0c165752508ca2114ee1a34cc295d514b2181ca4a45898c1616223c1c78313af15ec5308d6d12ae23cc0d988f300da00ec038829f14fa275c14690d293af) (ReplayFast.packedGroup 6 0x3c17780bf10b2004c038888d110a1ff441f86530c9e16cc12684611b160ebcbfd985b049607b4799424d892218341778039002600ec038824d049e5fec7128e7d1b46384c0f5830305863952456c60308a101be03783bd805a29f42108a8305de249442c9533111a20fc7b085b3007600f41de8a610d32163a1dec02d05de24942108a832a6622343cb972911e501be03785e500de0bbc9df88e280df0ef421082ef00da01c414e806f1492066c0ca923b20e50ef6320885905de004c03886b1115a182ca99888d112220fc3ec837d07020c941938195121a2594b888f61131e16cc3d083bd30b607b2456c8590d1e22b452182ef00da01c414e885900de00e401d819b032a3dd4161905a915b0df49c287d13272252a42cc02d12ae2164177806d129a23e41438071053a01bc49f819b032a48ea42cc2ef11f2003c03680bb129a0a1c038829d005a255c03780111e6e02c449a96bf024a3f7c0c2819b20e50ef6037801106d6579c15a83bd06391e8635e836b26cd179617793bf050e22a22bdc40126350946115825088471a4ca4544218e5610820e9c1d322a5108601689d6844b07449494107880a1e849c7402d820e108c42c802d26de08944568879264e227cc904225820e108c115834110b20a1c250857b0c6e183cb4395ab0f22218c1fe93e53096108424685e5044a270a2f2c037007a1884228402d88460d040838859050e0bbc0368071053a12842bd8637005a1c4401d803d06e6433489885e510c622c446c98c714ad22c6304857330ad179621181070c6e4784b4389268847041c42c828705de01b4038829d094218dc0168711007600f42118d6926de296c45b837312ba433489892d50ae64aea211c423020e216414382ef00da01c414e84a10c6e00b42f288ad116e234c1b18609007200ec01e90cb1f1a448c1618573032a5492211c8590c1e041c111828705de01b4038829d094218dc3748037007600f445890cb1dce448c717892b036615ccb9e83fd084624bc31099f492571284177806d00e20a740838859050e22c401c8f8d0076432c2bd8637128a0b0c52a48b1894200b449588b106c6296a495c92b094122c642c81072e5226143c8485985de01b4038829d094215ec08386370dd200dc01d803d14b222c44cd8d69129a238c111861503664efc76e90cf21962164385870908460ff422a89ca916312842bd8a59020e22c44a699bf11c522c6083863726de286447148a18c1218dc98792a925a1224e01d803d2ed6163c303973689431c443964229854a5422112c107044618dc497897d27361c543c84107820e0bbc0168921123618a4454822506c223fcc638966844b0bbc08388a9123618a434d8039007612848ed88fd318e23fa083c2ef12360bbc47c802d124215ec488806d007601c414e88a903660a34865870b21a500b61778a290c52224c34688b112c24dbc47c82ef1152482c446883f0f2e4d94450806d00e20a643058039006e00b401d828d2ba643e44a885b3045208942c68911036647ec76e8f8307325b0c08398228b1b00ec01e858c92c328a4346949f112e4becc68495185de00ec01e8651273616cc2c6891091631a344a889611161254651489510502088c449860b0c5200dc01e896127ae43e4c3b86f9111a1234351896b2ade516a4b0d8c114512546514862905de23f4454868d0d5261da493c2ef11524b544584893912635b449382af33320c943468a290c525054acd88b0924f35b44b089270d1e28a4305803b0df263044b5976512a125866b68a29130225826b6ca2926de35b44978d71112e64826b8ca2925f654ca6b6cd6d112e4bec9fc4d6db24228a2539c885130b4784c90489385de224c48188ff27f222148f08d6d11f20bbc9fc8885243629ca493ca29124e260634698c0912728a430588931ae228a49fc888523c2223441f868d0c161be495099430d4e26141438f6125f216cca5489809ae328a4305889312f935b61778a2925be259e9b788fc912708ac449495192ce22c44a88926964b1a34aea4a73ae1e22a2514c2ef123618dca098a2912de4dbc4a6920b11c528a6177891b0c6e1aa4346987711c5283634695dc93f30a8c4fc4a07a5d21c1a4a8c39d1b09252e52c877d1395238644288cda43665d2464c6a91b0122fe44d883f31d51796475857b11b1132e192938485df22fc470936f09960bbc348868d14ae179452d8d69055e29dcccc83251295179647084cb26de295cc6397350c52218c6c98a5885df22fc1778a07117e0bbc47082af11924dbc0368039007600f4038829f141a0a344a885e514ae233417391230dbe15cc89745e58bca238426580390076252c1928a72941b23849b784cb141a2866c63896e940f23849b784cb0c522834503896e941b0abc4cd4a07899627fe9a99327113e214a2f2c8c911c24dbc2658977134235ecc6342ef917e2324470869b09960bbc46686a927160d944d082270bca631c15392230c5e66b425a8a6d141a51d4514494b851a4d0c96f48cd91c24dbc1b28976919323849b793d7110a2324466981112b9233690d91e129da132a464d3d7110a47846ba48bf91c2132c9b788b1117e23ac34695b5302222da45fc4cb11c24dbc45886a90dd215ec6b488d9116e158434882a71296238c30492df1136226444b87f510ea5d1425988cd1192)))) (q (q (ReplayFast.packedGroup 6 0x13642b488f3009e012c38d88eb0aa6277c8dc90150d4e135ca2048eb8d36672a38dc8f311d6154c25c988880c715a426c88f30092018c34d890d13e623f4157890513a6123c1ff9811124602c47af871b0aa61a8cbe1490591e623fe20886da91fb1364031890d0ad223cc4f9806700ca013c024819b032a23f498085530eae0dd2031c4d911fe23cc0318bc714f2124c48289112542227439d98e09223013c02686a70d4a283c53785c92d992416027804b0a1a24142a98a0f2022135c8da4905809e012c482406389b223fc39684d911e6019c032804f00960d8c03188cd122220bc0cd894f032a124c47e855d0aa61434482406380ce0194027804b00c6066c0ca88fd0aa6241625c89049223019403482a525ce225c90088792e1e0d0c11086db0bee22ac14f939c91ff27bc0ca9921113e1f641c0828d118d136647989e509b223fc2a9490d8c3a547a482c6b50a0d23fe25c804f00961ad428388ff188a012402589c1148e12447ae8185201d23fe0338065009e0074024806900d61cb462289c1074a13a49a5839d0336428c852845d1e4913a636e93ca89b3136448188fc89b32414024804b1e22013c7ac806700d613a44fe851b09ae1362479c0490096154447988ff142a279448188fd25ce225c96389051e220604bc44905809e012c0c2900b08ba4042481c06700ca066a47fc06700ca066c0ca90be91fb013c02488f9a1723cac22e90b091e715444fb88eb809e01244c648e3a42656bc95b47a5b2a61e94c5e430f861e1a1a46cc19d05bd234e23f84790c090bb634d82ec918b13ac95e48b78daa1b24aba48b181ba48ca27ec1472cfa0c04091812909fa55d2454d32910d9224e007927125e9216600796ba8ef307e4021813507ce1de4149400d808a00340ea449b805e126a3bec6090c1631022f2c02f01a61d0a2cdc3dd006a035c09e8740818f00bc06387348b1b011c289850f2d79132e35b86e489530c64a49831c88c30654908992088430fdcaad43bd819e5b02177c3dd07ca468a163c031005e3ad214cd91b04d64872125c62b107e1ff424898c280e70ffc315845e80e3093c884406f8c1e603a036c0cb01a23aca01ec14727f6646201dc30505e21a6cc8c4039846202e404c4037892e124462f402d845e09ca00ac63f1c665dc4b4a97648027009c1e640118046104caae961f08a9003e01c800f0d360bbc01d803d002623fc00a88fd002224442c780371152246c9a985c90f8e245441f86271125004601c82ef002623fc00a88fd00221a2cc6b88a88027004c01b80110456003c34d89dd04961c0a009c013007222da009c06d05de09fc008802d0072003c009807100de264c3459385064a666415681eb133618b4ae985b32f4a01ca037c06d044609fc008806f04964e4c52c424b801e2214448921b0fb20d0c1be82a1064a6662037c22300221864007806f2b361bec19288853332486c150834280df1a34008406d80da003c34d827f0022186401c899b0c5a224cc8f886480db003c13f80110c3201b403798d70df625bc44882ad0fb25894ccc406f807600f4007869b0b1e16cc32f937d0f8e4dbc2e4884912de166c533406d807600f4007869b0b1e16cc13f806f002100b601c8011001e1a6c01682ef007600f449289a511e609fc0368a610b1e29f42d9806f8c5a224cae988650cbe63ca036c02d0022003c160806d09963572036c011007200b44d282ef124a5c9c4bd4039a716003a01bc2ef277e17944714011801e1a6c01c803b26f600dc21089a1002a25dc03882ef002607ac490802d1506094453697a50b92004453b403788420bbc9b98920802b4dbc007401188420bbc490828705de01b4038829d0842003c9b78a5d0c1200442d9842105de2484524985710ca21bc90087d9002a0c94382401588420bbc490800f26fe6662008c42112ee01c4177801303d624840168a832f4a29b42da81d121f9003e21082ef00da003c01d807110b201bc05f8037053a092c2d98011124229dc4f889d10b1a0a1c52e829911d5004601b801100de26ac4e582ef1206182c42c9533111a20fcc2584931379004612585b305de01bc42c858d139a004447188a9118a54cc446883f32b2234a008c8590d1e0bbc03780111236241431590f909262432008c24b0b66163442c80110c5a1a3c03790f92e26279c2498a328023092c2d9858d05de01b4038829d001e01bc05f88590022004c00a803b339a29649df8299836602c4796424b806e2164125829911c64ddc4a54299849600dc42c8421049a274447593770efa2972126d1d72a65092e177806f10b21084490891b120a1a3c31595d3115101ce4ca85b5132500de03782ef006e24144f6862d084227c430b88592a660a1c446883f0ca6125c4f14037806e0bbc48d862b10b21084490868f092243e44544037849600dc248848f148500de03682ef00e20a64039806f083e12a400780bf10b200dc163824d04760ef475842c78c36088c03682ef00e20a6431c83ff00e601bc20f84a910b2108401c803b1c823e448688e3d058e216ca418865111a194c37d8a7684971084471824b11d50ef61778039006e004c01d8ebf1dbe3bac161824f1dc10936036807300de107c254800f05de02fc01d80b11e5d092e30688590dce1a3c37d84910c1a18e41ff806d00e601bc20f84a9077a) (q (ReplayFast.packedGroup 6 0xf1600783c48893003c22449cd801e5cc2159c00f0565272e007934c9393003c9d849c3801e50f24dec00f268126ae00795ec934b003caf549a1801e489a4cdc00f2bad265e0079588932b003c9614993801e5c324c8c00f2a01263e0079476931b003c86c4981801e4e924bec00f274d25ee00790c492ef003c9a8496f801e4cd24b5c00f23a1259e00791ec92cb003c9824963801e4b4a4b0c00f2581257600792b492af003c8bc4953801e490a4a8c00f24912536007923e8057003c0154081801e02024a5cb5504fe2b7a4a2c3d5076d250e3789892927f1a0433c867f0ce65cfa1e8c4bf09720f4249bc617255524d6342974892671a44cc242398bb608e2497c68f31a901ce248807292571bd4a16492787f2356a492c56f3391248e348996a9243184cbbc410b825e042a1d5c3d5075500e620c80388b4b037c2d244db8a8e136a48dc4bb3195245e2a48be4922b0ae4c1d42eb8d360baa488c69b2889243e34d941a92171a6cac549098d36567a174c69b05d110ee021843a920f151c95149058cf256ea480c5e7319923fe1ed8a68850b1a3414248fbac564912477c6932c7523ae34796ec914b183cad946478dd6191a43dd7e9226d168e00783fb04364d42085c0f3021513661c696e4858b0c249f74241884a0ef2114d2fb24020a94a9885db06850736191831b02025ce2057c5fd06b902b6310924680c70124027806309060e9c47580af0a9e105c24296a10bf218f40568a47123e282cabe887b1132225c406920125f6073453c88812a3e267c4a7970f11cd073634693c5139e11341cb8754815b018c47580af009e0124241854f082e121431e85f92d420e9c05681cd121e28fc43d889725f608a4c688a4c845327f443d889b26ca1a9c1628a37121a250c1148240858b16d42d18397089a4adc4e041cd80c6013c0248483015e153c20b83a7114a113447596a1090a189405682c525a2226c44b92fb31a2226440b883f24f61a9400e806b07521364507892311de487c3078281039a217a26cc69d09b12296024804f00c60e9c4758483015e153c20b84850bf2189405682c525a2225c97d98d1113a1cec3528563114a125c48848a59366274c440951f096625fc9fa8932858b23ac03180af009e0124241854f082e121431e8a03317a225c97d82c532a629ba162c8eb00c6013c0248483015e153c20b84850c7a280cc5e889b107e5a8448b83a7003a01accca89c9089a136434e83a8815b018c47580af009e0124241854f082e121431e85f92d42196432f80ad122e4a8444b92fb32a629bca84888115a902b603188eb015e013c02484830a9e105c24285f92d4202b448782c50d1a2932162c65f0cb25424120c881132102b632c806311d602bc02780490906153c20b84850c4a5a84950889b107e02b448482411366125c30686530502232a120c65911d64a8444b92fb0d1202bc26c9953141d02b6027804900c6120c47580af0a9e105c24285f92d420e9c12086592542225c97d99530cb24a8444b9201015a248c440951f120223ecb8788aa815b1964950889b0f2e197c05688812a3e542445d892d112a0b1403740ad93a6229424b80ac84831964027804900c6120c47592a1113620fc3cb8689015e153c20b84850c4a5a841d384530136136447f892311de183c1118281048219440d685b30b6a162c52f48ff8cb24a8444b87c3a5f6654a26cc063009e012424180af0a9e105c1d384532d425c84024804b0f86059c1bb81950bad02be26c80ae91fb1a5c95248f383063c3a08bc15b29464c6a057c0af00c623ac4e08117148d072e352862f257d045e9068a150c52045c32281cb147e1a9495f41cb8d7e5ee208bc00f241a28540268019002e006c4878117147e18f4b049862822f1a94c5940af80c6013c024840d090a18f431285f9074e114c04d96a1089a483447586e9003a01ac1d48117015e289448f957d096a158c352887b324e226444b92c7240247cc0e5899e815f02bc44d8718815f114c04d8117089a007403583a9015e287425a987d324e265c53788d786c62f1a057c797089a007403583a908a602bc48583b3832a5c520e6c5970ca102be9688897258e226435285630dd247dc25a987d0a3e179c0e589010136072c05788ba8397012402593eb0396059ccf141cb978e0d6ca118952822f2854523890f147e12d443d889b112e1e5c963851f0bce235c057c28127c902b6027804d007e0124025900f222246cc7ae8115022e07340e583b1076602bc056470f8d2e1c3a475ca5109b3019c0328049009667921d3c5eb0be21212031c063120a276c4fb88eb14a1018e47988ff11fa136403183a70926273a1d3c3a700c523f626c806311d7123c1d3471b80ca005c05443a78092012c47e406380c6007403589e90e3627cc47589ad074e019c03289150336241a48ac39d13d12446024804b201e3d740c2855a920f012402590a91eaa061480248eb91e6007403584110c42536238dc907112e4bec9c9406380c61c6c4758937120e225c97d920b118d241e0278853293e4b444f58963239a241a47ed00f1eba019c032804f12291c6e03188fd0c2e136438d806700ca013c024804b1222123c8078f5d122b066ccea49119306238438148fd91e623ac47f89ac91d7136403380650336013c0248195215e674c794471b855e) (ReplayFast.packedGroup 6 0x384e9d48ac10799384681c8f730586409a611c48f15ed2e568738ef3047644ca5c7c6a90d4a1a9c611484797222e345ca8847171d2c8e24b8b229c1f037c0404e0d8b0656b2703c04b009a0c62701c01f057d37ee466882f0ab137ce31e8ae490ff056cc35887e9be3013410880809bcf139418f4cf18d2233c4bbf4ddf834a07126c2c22731b53606348869517c535f65ba849116c12c8e2488af2964345f47d084c7230d2106211884123f52c7e2b985e2962b2c2ca5c8c82961700dc62a8493189d2c0624b8c9695cb1acc2e4981c95a7420482e82c31ef12b060138029057d23767dc81851e391f9e2b983e129c519b613493a30c090d8634d82af06c21f9a2f1cb150cda2c8c46e8b0b0f762b942f18ad3096a045c414851f0bbe649c5908a298c42150447e48dd8cda2c8c46e8ae52afe28a246ec5e315a623745608a0f16412b062f18ad30cda2c8c9fc888523c235f44298ac08bc719b45918b15163e648444b92c70bc62c046c08b211b0a52945854a0d8d4e18a45064dd3a1ba45341618f9a9ba31a3447086fc9b9b54b492b8d749b0365343368d811645372e34b9432952f0ac40e04701892e1182336cb150e561c0454b8195164219b43e88381050e2c7a556c4b912851c063808ad328421c04569822f06da2b043958aad164236360ca91dd0cda1f42556d48115592bd6aa193dc8e0336343958b21163e1c045808dcb161615242c48af49b971cac59094890abd1c063958b21291236342a3854b16162bd40ad84050e01372606180c1004201dc0f54d81b2422c7a514c5e3160119b697d94968bc706542f194251641178e353871711321edc2f18d81158228a4569866d1b9136063538d811b930d9455645e38d4e1c5c44c88171b92178c5604dc989a628a4569866d155a370e15686b7066a5244cd494bc94530654a108a972e2a2c7a336c6a70e2e227c3ec889709a623746e182a504522c2c5908697032a0dfc1938ac10a7e28a425886950cd9370e3538717112e4bec90092c7276e2b9443485e70bb21c0c5909237155a36fe15283429b67106c51b4d8d963e1cac59086b11b1a2b4ca438a97050e368ea4b8d9791221f64c2f4d8d963e1cac5908a59152e5e645608195054e48c45858d8d286e2c02443c55b110e1c0a6c9c4b530d1363658a8b1f0a8e06543958b212f322b0446e953514862ab26c2c461092e124c57298bb15e9360608c82fa9afb527ca108a968ec71d8c96f4d7b804a130a6bcc075067d21ce15186eb096e046443987b505f535d6156833505d935c62da946e9adb3e8416190e29ad32cacc038aec9abb183424b86569ab718a4113828d2d0e29a4a8788632f21322634a82a533592f9603e944696f7085c10e82ec96b3183424b98f8967f0e341d44a838c1a20fcbc8885694fb49f442945dd8bbe1774c574a77851a09fc5ac4a6f809a06844e64a6b8ad21a643434991a832045a3ddd87b022d1c6608b87170e3220a43dd491d855a0ba248cc031026e035439a4659829e5b1a2f1c11925b91716354811710521ba425a851f0bbe178c389992d112d045e44e8717113a1c6444e99210d520a0c2ef85c5113a4b44c9087112afa18d431b86a70d52508408b8a6e8b8b227496899210e224814abe86b30c4a5ee431a86370bc21a9c35486650cb215ac3e48b8516d2247448c8b3f16c61bbc34b83c72952665c2e48b7b10fe29bc53595bf097a17144c8862116b129c65d18ad728de3222537cb4d14db318c5fd92e918dd29ae11982350dea2da459f8697131a52ca534c2270c520a34c4893e494cf1d9c3c098550a01299632f98d094c3082cbf54a5f812202a252ec38126d221e252dc3f92af52866360863d2f7258241e394a903ce084450c898d083250ac24583f901c24c540404a19a952582410881e7078e1b0431e97b914321404c7181210292258c007848a85931a4c0d99901307a0b2252cc60b0e062234442889124f6486cc274a5385025dca524c6eb31fd28e6207839494371b1c3d84a01805e00cc01a80311f0e3adc2238f84938f3bec77185971dfd25263078a489227085419f48df892224da451d8e72d411ec693397608853228c2148a1b122629ac5078ad500661ec453888df14ca089c452862931211ec6489872b14d510a65008ad5085225241528033006212d434a97e30f620b2a214c91314d600bc01a9237138e28e45298429092e2992529c91314d648dc4e387efb0021fba500c91314d60d8c017803511be28044a484b50d2a5f8c40793650fea47ec529869d2866271c200861b0855280646f891314d648dc4e3861b122629ac0178035246e271c200842b0fe620344518a570cb64fac39589d70442299453891e51401295e25a97e292d30b2c9c88244922725a44a488df0c3200bc0198861111a1e5c122822704462b54c08891292d31a3446f8619005e00cc018920b111a222c3cb87ad048a0b2c113822305462b54489942112d12926017803331b900ee0a3803a801f003c9a24a43801e60ca51bc00f305515fe007857e9347003c4d14a33801e5d0a514c00f3355286600794d2941f003cc8a4a0b801e5f824fec00f241d27c600797ba93df003cc51469f801e1a7a4f6c00f23a527a6007983893cf003cc1b49e5801e408a4f1c00f2e99277e00794b493bb003cbe949d7801e60ba4e8c00f30e1))) (q (ReplayFast.packedGroup 6 0x41fa8d1ce2105d145e6aa78178a2bf5a942eb515d96a601c603891368eb31d648028f9b20f93e467c88f809f9f42b47c0cf811f9e010c9cf5153af3258528a7cecf1f321d12764c035005e3b227dbce191f6d44f61f9838d0ed944ee0f587da9dd73bac749487b90f64562891d65f0bad447e2a1905ba0b63eca888c3f30a3605248845005a00a3c7c32690c99fca060481a4feda442553a761d69708e2175a748cecd215a23647488ec301a647e277ccfed1df24324101911ea21303042eb50b7aa9e05da82dc87b20b645927d9cfb3216d44060a49070a1fb43f43419830a1fb3ec4bae991aa1ef15b42b585fb079a43be320957b328101c60388f4ea11b589c72247598eb24232875c20d1c4132866508ce31942124465d50718de2049495e86bd2ae93dae838864d21193b367b58ecc9eb305247ac50e5a2720dec84f50df843657d286dc21f04e643660d181c4a1834304c2d50cb8c8609d20e9d05f03a63e36865911905863e3286ac021012a5862868cbb7092e2f7a867c36b295d43161468287150d430627387a6a16730e42498c1aa1630a1c5a941d38c9a074a857d05f162a2d4c1438a5ca153614c329505ba0b644da851d09921434284899505b8c9a416a850c37b22a942260c190529f3b453c7ce82c321bd420e1619164a0b30654c334f7ba0b23dea7cacf951f1d074e0e990e4a0eb182c30798e8a0df182cae49532a0b3420c161906091b323647bd4ebd806200d40178ebc9da33b4482c4185830a3d327bbd08304024182766cecd1ed204cc7bb506d96462ada832c0470086402282fd89509265c7a82ed13b20b70dec8ae4fe983ea07c47674fdb9fb63fa27f6cef91f413f6e098813d1fb619347f64ec99d923ba27ddc04500863eea768c0d51da1416676880d901a23b6215fd7a5247206a418682be9e3f41640c090169dd723947758f1f0c9a4012813c3f713f5400e24183ed2005408ed0098450bc54086850864d2131406e206848485df0f5c1775019a2aa3fe417b9106a01f17cccc04fe9826204f47f44f2d82062572408c56d10213c7e7968f1ea00f0a345584e138de209ccbd2871f1c254016829818120213f3e7de864d1f9d3ece83d864d21813c5e78b81851f6523668349083203e23648304f9b8c9a5ec47cd47598eb2453a801c6411faf121c241841507993e660218f989f7f3efc32b4f819f023dea7e9c25b052d3f260c0904a9f2b0dec7ca4fbf86f65bea7b5c1371ed53ec6378871f069a1a1a77cc20703fe08147d190da9def06fc01481a10fb53b2677c864d1ded3b16762864d1d913e867d18fa09f5f377c0e2856f0d0d3e8e0fa95f91d9d3e86100820921a93e067ba864d1f013e6e837864d21111d661bd9126818f031c3ac95189f33011c0228fd6898b189c2624f97809a08340404f91891a42b41f283d72d3642ca7a0cfed030a3d02782c297107a0d9c321820d045e0db413d4f0381ba359a4d6c497092626b2780c55522913aae7558f029acb39246b24ecd827204dc0978fbe9d873b347614eebaf0e1c9432b4e0f8092383a755ceab030606047804eab9ed2061c78245d78bae3aaa27cc4f92ce60dc2768ced1019e035c7754ed19da2034c83b4f8792c648727c2d68d0afe26242564f6b827a04c47b5465791ca38da32ac6570baa19527c1c03913853dfe1468287152527ee4fd84ae8bff17bc2ff84529ee74e4c34594ee9edf0a341438a8e9ecf2c8c571849315b93ca609b8f289e073c0c7b781851ecd35f611893af04e92d4e5a98d7d16ad3db63118a5e9ebb06147da4f598de2049438f95749e57013479540a38476028a7aac23b0bc53cce11d8b1e9e5f03cc08d4f2d830a405a795c9c30056068491a4f29827604bc7e44f25826204fc7b648ab851a0a1c4554f1d8ade17b4341947305d93c6eb7981269e2b038473f4f13ade60492787c0e101753c2607384ae8b371d842cd4eff89f604aa77dc6bd055a0c6a779c69906b13ad675a87509dcf054cb634ee38de21bbc3964eddac0603e476e9707061e5192770c5ed0bf6114276fc30f02453b7618a96d29daf0c440914ed38d360b5c34345878b0e0eb2767cecf1da6081c0fc91009da73b3c87b81fd223d3b3e0fd8209040a43f2766c1fd04124192761d06d03f64222190c32101513afe27a893e9d6f05242bf4eb584126052759c25f041a07aa4f4c2b513d124d615e8934932312d44c84eb180525d02755cfb12036061478a45d78bae060c0c08f08861f139418748e59d2623940c08f109d3f09a49f44e93a04a23947954e919d9e3ad47618ed31d9a04bc17b81fb0586586a747d7930d0d3a365708e6530b13a2e249932e9d1319042a599789d0f1bb4115862d2e76612a3e0c22726a61f0445245dd8bba5b9a741c6312b4539fe1f884ae9cf7089c30c99af068539962878ade9cab183441f87f5084e63dc327485982a203ac42c42d38d360b4a728c6193375199e37584970802194c43292c70cce216a007c049001d393e0d181be9c9304ec09f81411eed39162fd85f50909390e00f80ba9c833b5c11d905e9c7f55d4aec4e3d82a6146a472c18311c906962b48591303200940d294f29c6f3c4c80c81851f5d38b6287921931793896875915905863e9a711c6453239380e0108e029c4306a40f74e1f957e046457f4e1982263f2c0c081851e35) (q (ReplayFast.packedGroup 6 0x74cb83814f000e190437885490e4a1c7432c86dd0336146caaa86e107a64ffc1f6829f0da60b5c2a1816f02e2107c20697e71e363b4476488ad090a1ec4ac18f1d03e202ec0418ed91fb6453c3a8809f1ddd0b5eaaa829f029e066c82d41d383a6001c32086f124420b5c1fb84af33ce5554aa7851b323605243ac843f11b237fc70980b91e5a19b2709c3712c2e47526ffc29f0de24bcc8ea8dff20b2432246cc2d707ee48840e9851b0292555414f954f0dc202ba3acc2d707ee146c0a49221000e19040e9991b2a9e679c25786f10eb2236405c82691e5a601246cd65f02ed1d660e982d707ee146c0a492212a9e0b864728fb685af48840e980070c820b5c0a48125257a009cbcc86bd23960c44721848320060fb475b85cd0fb50b5e910872b03a6001c32086f10dba1b84cf395552a9e1b1c369991b053e3d64748807d1e920b5c206939509020b84bcc80b904d609a479697a51c261f6c21b94d7058200a40e090050eb10b860e980070c821cac36e86e12442553c36386d33236555414f8f591d2201f47a482d7081a12049ca83710176008c00f993f0fb60c3446c923885af3b34320854305c257fc2d08ed102ea3af41b382c1200a0b5a7a4d5550c82579c9798f49081a4e5424080bb0046008489d4f498c821bc42a190f72bfe47547a499050c453d660e992212aaa0a7caa786dd200a3eca7a4c6410de2400c8ea80bb0be2008cce8993f21dd3bae2d3831e9d871a1418f41d38e4a001c910954f1d86001c36992212aaa0a7caa7872b0dc21c742a486f103a6150c2068eeb2d4a17b4b7f998333c13bae9109555053e553c37086dd0e4a3baa0e9c6d32442555414f954f0dc21b7438e87250de205dc0e985a11dd61b2cb524eeb9db24a0c773864d21413b9e826818120013b6681090729d9f0b041b341d3800e4884aa786d30e4a42340e94e9f87ee146a748c51b33a22a5e20b840d0a85236629e84c28eb33b3c7668f911db241dc46c823b20c11d4e206862108a502be7df8e92800f001cb8395552442001c36e95bd053e02bc3a9951502c23baa3a9d55533ce4884003814f0da61b8436386dd2b7a0a7c05786f11dce066c05e80230042007c088875302e21d623a9c17b139a0b5426196410d0d0b5e92d90ad1f0242e205fcf492121001e9109555053e1b4c37095bd017e2a5c7f682d7000e3d64b7f87531dc1001e05786dd1fda4884aaa829f2b7a41740034e4186e208dc15b9924800f1b8405786dd0d8e1b4c39580bf152e1c8c7f68ecd05ae107c9109555053e56f43788ed11dce4e8406080bd1d3e521c13580230042373476796ad2fce3af47cc81c102ea0d9c160900520fa3a447e7906920c2390476c800721753b9e05786dd1fda4884aaa829f2b7a3baa456c5f31159376e1af83711aea0ab4c5c4dcdadfe516216bca97017e1b4c91095bd05ae3d64365d6ff21250b5e05786dd1fda4884aaa829f2b7a417416b441388ae008c20986ca952f02fc91086d32b7a02bcc8d85f5152e37346ed951503a5376e91095bd017e02bcc8d86d3152e373432191112add373677381692add2a5ec8d85f50bee17ac91095bd2a921134a8a8ee703a744042eb40bfa442555414f86dd2b7a02bc7f680bf02ea1684054801f152d02fe05786dd0d8e1b4c39580bf03a63fb42a192212aaa0a7cade99e71b9a0d9c15998310d023d646ed90052171376e37080af0dba1b1c369872b017e074c7f6854333ce37341b382b330621a047ac8ecd058248840b99555053e56f477580c104d640147678f909b9b488405786dd1fda555414f95bd296e4bcc95e80c11dd52a5ebab8eea83a71b4c36e80af323617ac39580bf0a8617dc29c84bf2f460d6432199e714664884aaa829f0dc256f437881d302d60d9c6e6910883a70b9c0e381d31f3a431489340bfa442555414f872b0da61b1c36e95bd33ce02bc37880bf0e460b5c05480230042007cbd189cd098659047b6858f037e0b4c8bc42d7a44242da05fd2212aaa0a7c39586e10dba56f4057931f1fda447a057c6d30dc21b7491095bd0e421c7439286f1015e376c0a786590a364ffc78d8a1b24ce02fc093952d2d3a52440b6817108ad02fe0a7851b07464884aaa829f2b7a0b5c05f816521450b5eac192212b7a196478d814f0a360e8c1e995550afe107c14f80bf02de05940b8853d1da20b5c1748e211d9e3e647cd864d152e3f6c777849b20550b5e93382d703821a1c01484c2817f560c32c92212aaa0a7cade8457201e029c0b0816d1e3a02fc2eb4f1d84e65d6c8d14f1ba12605bc7704ddb815e376c29e854c9b9b052437086dd1b9a3c7478d4f919da20b1c7c84ddb8e4a1c743698fed0de205dc2a695152622457a61ec413013102be9109555053e1c8439280af029e146c9ff954f2e0e175c06080bd003e4354ac19760815f4884aaa829f0e561b4c37086dd0e421c9437880af018202f40118021003e08c4bd196ad2d0209ccc2d8ddb04da07bc3119583281d02be39286dd0dc21b4c3958fed2aaa48848d981492d0241c400f80ff2dfe3c7405480af187946ce3928fed0bad03bec2d97a503c209ac077857ea35f4e8429c50938bda17ec2264f6b8bda17ec22a42e785ce495254bcf6b21250b9e54b82e69e5b1a0c3408f2ca0ff270c92a414381f2050a82ed5151dd53e6e8b8905d1f36) (ReplayFast.packedGroup 6 0x241224dc0330ef1113e2ef8900889b033c24d41b5840206d21dbc6f313d90eae37989dc871733ac2488cc2861f0f6c1db40718dc201c2049c4b90a8e14ca038c07102c60e2c396830f1dc61b4c36e964101250e2e038830f1dc61ad452f8155006a1cac0b696ff0dba593c98886810ad615b428b84d32cd23b441b292751d863f6c1c58459200a139c6e087350fca0eac74c438b8aa2210a187c0710d6a145c0b1830f1e1212bc253806501c20e2c39686f10a965afc16b80f912f63b721c5c6ef14be25ec07c8870861f01c40b6807102c61b4c8138f6b0e5a1bc4049ca1b05aa414492e82d680e32574227807102ce024c396854b05a7545427587250bad024e4ae8ee30da601c40b3872b05a64834a8a806309d6138429b93110126106c4d18a0f06ea175a169c72b12ba1b7427584e709c201c435a85170aa252a439587090da61b740b382d30b420d9481584e91f663d043ac42d38dba059c3848ee305a60d8c2a8840d089a0c3cb2f8fcb1db23b9c3269282861f35dc1bb85d685a7059c3848ee30aa2103422686592cbe3f2c851407180e212e429982d300e2151c39642d38d2e01c490684b90de60b4c4ae86b50a3214dc98885330c0617dc20e841b0a8e139c27580630dba28dc4d185ab02ee063c0cd96b9110201dc1ba93e1215e3ada038c95d0d6a1b4c771830f00e21b2c39696bf0a960d341c58fd92d720b5a365c36300e10e2e28c84e509de0e2c1b945ff80723cb2038c30f12ba3b8c36986b500e21cb41b3854b0c823f3c276c4831fb2121c02789c880e32574038844f8dba405a038c30f12ba1b4c16984eb09ce138439580630a321b74a548ee30d6a3f3c0bb819b00ee113c80184a903e201c48c9444f9c8a0ddc1ba80392d4210544d1438b8bf617d4240430f92ba1b7480b895d061e1b741b1872d09d63e42187c95d0da6146436e82d3061e1cb41b3964120a23f3c0bb8f810336405c03b96411dc6138427387210e4a4974484985b27c238848ae8e90861f257436982d306ca1cac2a880631dc61b7435a8fcf07163f141ba891512f60c3a1c5c5510d6a145c1c584e9089e417c5858ca12e463d9a227c5511ec90b4e4ae82d3308613b47c242d392ba552428b81772d720b4c206844f09090dceae1991885a70dcc4ae85ff2a921b2c28c86d30e5a0b4c7f884eb2bce64627f8c6dd12ba405c1b9872d02ee1b74b5c895d1fe10b4e1b9872d0da6146436e8177033601944ae84570bfe145c20986cb0d6a0d9c8289057203e187c2248f23097a0b4a82bc6d306e61cb44ae86cb06ce414436e8f9182ee5ae47f84f659f223d940c390529fe31c948108f81233e1934748437382ee5ae44ae85ff0a2e104c36586b50e561a5c310836506c6154436e8453081e415c1b98fc49f0b1884396495d8a32563c28b905901ce587478484332aae110c053891b12ba28f439686410a965afc37886d30a32563c35a85171e6a18147c2848b069e01a42718f0713861a1a4aec5190dba145c82c95571e121b4cb0e97e7014e110c21980e72b1e1ad4377836506c61cac7f8868120b6673c4ae891531a5416e275847110e13fc648d85192b1e416c7f880af20af146482b4ff188e6003cb4791d51e6a3fc486d41dd83ba0c7a82dc5192b1e13ac23883d2a0b31464ac781769e830a341bd81951e3a3d0282bc04b323213944d150518de21464c8c84e5121140ce2fd85f5206625f281ec4e1188a1542819c4ef091540ae3779253075a1a1c2c5969328210b8e1f9962b0dba1b4c50d82e305aa63f489e8942a04f1bbc35a8a5f1ed75bfc7b550219fbe40b40c38f36a03f5dd4b0084bb0a150e2ea1496c90a150dce28b84572ac25524229838b2eea1db45729695079609d41b9850aa02f47048a5864d2389402e07095bc9fb3120c9c18fa38bf617d42434ef987da0f2a761cfa31df10dce7618372885f3b5421791f88b2f402c80b85971fb1403e30181ab12c5400e32298ad2d413fc6133924c9fbb43948ad4fcfad7205da7e5c39702aa09bc1348434942f4a849548a169f8b46548d091389f033e048284fbfa18641f432690b89f6f0a1c1468a909f3703ac0b390269ecb3d7c79d864d1ec93e467f290110c9a405a7c0d0330c9a415a7b6cb151942417c164906d2d0a35a27aecb151942417c2da972316462b9a7accbb10b6a2eca7a4d5810ca53d16304860f0bc501c6038913730ce0a3424b8a8c85af0b5c85f4f358cda475278fcf1f2185148625a85209e4f4dc4a6f4f21a19241f278ec5e30b6a2c5a78dc9c324693c663b396a3090939061168e409e2f01dc19f4f0d871a130a785d7070bad069e0d381ea984b10446124d77881a5a824bec6710d061a044be487190e235da783c36702f1196632c8f0703063d72783cf1903023c32764c1fb22093ade8228e919e9a061c7fc4e379e6a40ac0c38fdc9c333fc47a281872079384e13092a69bff0854a08447988f2671252fc69706ca1ec2479cfc51e2e060c0c08f0a91b30a1c71a48ada1e2420c7d547599c6e1d640c181811e0d1d6679081871f791b1e2fb80e514bd19667e38f27030e407a1e9cfb71c3223cc7e542d7a0aa060480a41d388f6097c2d8400783a6053c74f872b03a6053c003864105ae3a44c12814f0c821bc436386d30a36679cce885fb082a106493387b1138653ca16bd2210e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277c2a599410eb64eb42778e291ade54446e2842505ee302216ad88d0a85096e12d872b000203b41fb80710cee1a04b05825b0a96673c4de8155072e677c34185ed05aa27ec7cd816d052e0bb4b448f0685ab000403883f70cee1a04b05825b0a96673cb5f867d02e205cc9aa903284b70004038848d0ad209f400186291e8a194c081c98510c502be0aa80351cb237f474c8eaf027a0b941874071815e000414b86ef0d6a297c3858709020601c412d99ed081a5eaa038c0af0e16040c00082970c8a1bbc35a8a5f00e20b5427384851aee67b420c978f02ed0b5600080af0dba040ca5482970c8a1cac37786b50d2e0d8c03884831fb2121c02784e30782180c20c89a321d66842081c001015e1c24377829702060b4e06f93a104b5040e00091c726560004057872b0e121c2c37786b514be040c2a88177207a1b1c36d410391ba02bc377869705a6427ccdb904a815f040c057810305aa152c39642d580024d5403881030e5a1aec37887230da60004cf682d5272a57fc78287b10a8605da16ac69b0e5a1c8c37884ec85a713c460c4103820612e4369872d0d76151c48390fd021725c46d983668207040c00099ed0a86042c27585510de21b4c92e83d301be545472282d502ed042e0818543000267b439686f10da614641c586432f32646cc8c826105c1040e081800133da01c439686f102160b8c169817685c70e2c39686430de21464369800133da5e64c8d991904c22372085c16d05c6115a081c41f00e2000413e850d02d605c40b9853d0da61cb437086dd0de21aec28b85190716190c1d48e1301be59c412f93132742383c86087292daa020c12d8dcd03ea13ac273925d1402187c7cc831902060bbc2db835f0ec2042c5dd8ce519c62bcc3ff8c1282170c647cc8ecd0c5612543a0810b0e9e027c3ef99530d1e223444295030f2e4bbc78e823d27ca06cc2f391d91a311f7e61c8d311a6e1ffc58d476189261d84a0299528ec342cc5e08cf319da1ffc57c45b78632020c70182c10216064c0698ed482173b343a0874f0ec2027c75d810b2fca3b02081c319203212940818c39185e208460d44a58c4e305a1d4c72d0c861aec36983a90e5213ac2eb43a98e4a0ea213dc643139208bc875827a8753359446e438b852e00021b9ce910716124c65242638cea1a6cb0741ef8c164ab4ca941db89725792038c00107ee582c076955b081a07bc8e38f9700e2188413186970dde15041b18365052e680cba98fd32daa1ad436e864504f60c6403481db253608c44c6881107523e6c2eb42638dde0a5c12cc25904c618120f7c00107ee582c057800107ee582caad8071081a1cb437887230a960a5c12c82612b22181421f82e08207182c84b995280e300041fb955b2c16103427584ef00e21bbc31082971fa64872038c00107ee582c03880afad7e1cb2038c4ef09d600041fb955b2c16103414b800f84c24872000c071015e17b434085fb2dfe1c2c396800131163752000c0710e161cb405796ff0cee1a0434181710002040c61e854b339e16da000c0710e1602bc2fd872d311a05c42a1841f02d6145caac85190dc25bfc36e8155006a134c3dc81ef2016003c22c81f5000237a46ac8e011b2a493c6fb8deb01a204e41b9400182aa24541f08daf00020dec6cc8e53094a357a000c2e50fbe000471d491585ca055401a8dad1d3a04dc4a241ef815e01c428b95590bea1c2c396867709d61ca43dc804b0bf662340b88543083e05ac37086710ad65bfc36e81550d0217f433e85690ade40cc4bd9541122a07bc70d8de504ea0dc41af8faf204667cc6d783e10322060c2268d529bab660c2a14c3d87ee17f42568c3d1ba916de33b86810d0619c4c1885430cee17ec340867d0bda142c0b88173330616dc4be4e91892e0e2a057c6dd015d23963ab836691bb239446e8e928a43056c29044a5808e12923efc137027a3e2a1b9c0470e8201843ef87ed06e500060238ebd00021d044a2874f013e3ba24a2c0471289376e8fa8542894b04dc147844c86e70e1ca9f83ba815f01c40b58e910de202bc038817302e21b4c370870b0a321294272837320a20d9a252cecd1ab6139c39285471db2150c9418ee71bb6107c326820720123b147da906509493b0e206994081df138c02785190a2e220c4f780ef06e127bec5089ee9bb74a0c77381810c9a4112252c3db089902be038816b0a2e01c4aac86d30dc21c2c35a81711d221bc4057854b23ea1904b5f85431aca10fc2188439094a18141ac89051e6a0d3cb3d804f09c6250c1b38f831bb502be74880710da6129caa0900b087e10c40578ec320a2175a761d0c10da601c437886e10e1614641b399a325ee07b43d099190bad02be8058e910dc21b4c6b28725015d3a46cfc807084a30a1c1284e8988e2402a622c4b9188930f68059557187a129a722d515017a05dc00f97609b8327c418e4d658d761bc460cc1491831356e8028fbe983355d476f4011814e00420e6c6850399294e09b8d64948718447b94935856a24d251bc60f14a527b63068d5a93cf182cc7d459f8d56167a0fbc1f72a45277e8468fa293bb04bc79749c98d7a433a4aec4151d11103e09b8f248743103c1d0491b920e290a482c4151235224e70388929203184ca5548438c5a516a3bcc35f13bd1d6634e8c188d9700944f344e98d0a) (ReplayFast.packedGroup 6 0x245663a8c6b18aa053464145dd96322c2457f8ae3029b18a435392be81df259439680ef0e1e18845e3891481df1cb438785f10a6a1c3c31085f30be217ac5e386ef0aa614dcb378179098203bc2d0927502220e9c8e3814d2b0a2e6413a85dc91cb1a5cae140ef81de3c2400f88e4940306cc895936b21c1265624b8e2c92f706548474945832a422a48ad66f02f21684b8385d706ea241e156833529221adcc5c48e580fa04440bc47e786e634f23d8d20125f639ea37cd27928e516de19e85b68ccb461484785552301146628c90be8bbb0ddc8914519a38215548e1450b8a9e470a276c54f2311139e632848f18b10f2e7d4915b058643b21c5ccd1091e33da187c2c304762a8a177c61f2e810b8625a85dc84bb0384256421fa02a5ff482a40ef81ce0c82038d09d1ffa0604824400d84521f448ee400380e203bc001853f2621000e03880ef0ad6000428684d306c60d9410f86dd0dc21cac001957d0d4a18bc006838b05dd087e3858070821734bc1ce8cbe80e303bc2b4856b0002042c0388d3b1a6a34bc4a2868d0c221be40014071821603bc000850d043e25ec0388002843f042c07786810cfa15a433885190d6a145c000850d06be3ebc170825d0dba1b8410f854b0a15087e2fa8155006a1a042b5856f339e579ca438283052e07cc7f4821f0102031470b8e291d5e3964022832b0fcd097608580ef0a1a000428b835f0d021ad42b4867d0ce23ebc170962b0bfa1a0c0b5817306ba5e0414b86dd0dc21c940ced0231c8e0dec72d410b81de05542b4856b0002042c0ce8d3b1a6a34bc1ce8d87197e61cc001419d81de17ec08580010a1a6234001856b061d042e0008915079503be35a866502161a5cbe1819d01de0004523825d069a265414b91f502b2278a12ec10b033a0004332825d0e5634f212ec3650a7e4834abf84e6821719940ce80010a1a042c4bd8d3d00e355fc03884ec821706740008a470cca1ad412e8547021509760ce80011906199469d868d04ba56d447282828ccb19941b18665033a000468e87b1128a34f23d8c7611a751dc699387708ccb06740008d1d19060f2c39588231a790f2e68e8c832fea34ea0cec19d06c6067437a80ef0d6a0004396829706da521cb4486d30dba1b8427596a70f624974860827b2a2a05647e7425b832a0ea20cec19d0e56067435a825b0a8e241c085425b81de09f46d1825a85c710048f5419d81de067435a86970002143417197c30cca14fc906957f07951996150827d192e065459596052b310b8e077819d0002143426982e3071709f41b2829703b631e45d181950b8a51049e48a6d0cc9067600080ef04fa0e2c286819d04bb0004286825c8717353c64a81db832a2334978419da92e23840ce410b8972042a077c0ef03b60e2c1b18945800225ec68e8d3b0d1a1b7437e888d110a49ec977938f19ce5afcb4494a906d62dd469a82830c66519c58c40ef87161cac0ed8001190634ecbfa80ef1a39076e0ed836303b60e2c4bd894493f705ac8ce497b8d6a12e42a386d321f925160ed838b0002143436e850b2d7e5a24a54836b05062514ca58d2a928b06549cc9323106a2e146a4927b0c66519c594450b832a142ca138d2a8a174c8c9e48cf483b70e2c395891501df0e2c35a84b90a8e076c0388971094e17dcae786d30dba49a4be18d6502e605ac077850a922b1434ca5825a90430dbcac1425b8002143412d47ff854a14823efc617091e221a3b0d3d532e2225ca0f46658cca1a942908ad48d8f1aa4a8545b7867602022b6c4b5269e4e3a1e9d4bf271d0ea61938a7c8717000428683a907160d8c1af82e100e20f4c276c4ed1a7632fc673943b27f113b60ca8559105e1cec8f0920525ce33d21e9cd3d1a9e334467b868d28110e2e1d480010a1a1b7439698fd0dc21c2c1c5920d07a60f2c273cc83197e339c5ee80af16310f2e1e58b1532ca318a1e9cd3d192e33445f58b2b19ee5514b8743cb832a37ea12ec25d1a9d0ea636e872d31fa1b8438583632afe0e2e000850d05c60bbc64188231a390bbe17182ef18f22c3c5ea8387832a2334b8787cf264e0dfc1c0889f064e09fc97392d105062dbc5038cdc85df0b8c17794a9061f6774abe42ef8aa2452c8b6837b2792663cc3042e39a7a325cc2c8d2c85c30b84171994b1a3a2c645ee91f72e2e1aa45ba9421186d0b8e69e99511a590b866a78d3b1a56065416ac5590e76045a12ec68d285e34f20cecc83032a067212dcc9530b234aa0ced427190502be31a861b044e5c3c9f893270cc24eca038cddb2419003664193df1a39000616a872b00e2000416a9169238e096ccef85170dc21c2c006845913be1d6c9b699ed1d5a139c6f280ae801b01c4370851700020b5414b824922d2471c1b283630bf617b412d8155072e660ccef856b0ada0f2c00680e502da3e5c0ce8ea31c4e395c70a9a0b1b4a09742b9924a833b15a42b5905f1eba5882006c0710ada15ac28b83cb05aa000c370862900020a5c124916906ca0d8c2fd85ed04b605541cb998333be15a413e82e102c649d4bb0951101e2685c0068ca11eda6802006d36d02aa00d46ee8e951c4e35ac70a9a0b010e0e1c0ce800c85c30b543858001238e4cac0bb42d5800201c4cef825b0bf617b40aa839733061cb42b4856b0a2e4d8c37082d51cb23abc75099d91942)) (q (ReplayFast.packedGroup 6 0x28f222acd890eb63792178c45505e20154cf042f182e20bc402a99e108ab01548b48e3885e301543858d9f1c72249c3418b7b1b560b962fe868306ce61bc39640a59bf25844773405585ca0bc40bd80552c8a0bc40aa839705b61b7c17285fb0bda115493a80a50ad2680c81188711c763282178c2e500aa05b473940a580aa0294172817b05b649d46e242e580aa05c4740833528ca36ea052c0552c8a05542fe86830ad21b7c0529635262205b41ad8de11c2e3abc2b98d1902b631fa052c16f00a9016671881550ad2358c7058f331cf101566d4805500b21b7c7378dfd0a8205d42d0955900fe1a0c91a887105e2398202cc70b00ab37f402a81750882150c34186710d0219dcc188f551bf901566fe86cf02e637f46d382e51eba01546d5841f0dbe17f4341856b0ade3d941ae8367066a0b64afd936d00b2055401a8d731d2e1d043a78a35014a11346ab42e585ca37a40688d589ecb1c943964f5d8cee1a0434186710a8660c47aad5a50e5937f66fe8da89ea305541cb85fb0bda37aa27dc4fb025137f66cf8dfc9cdf05541cb85ed0ade39ba6cfc155072e17ec34085ed33061c2c2a1872d0a721c946cf4ea981ce02a274bce9702a93a0693a8dbb9bde37640c08dba9cdf0854a394dfd82aa67f47374dab9b563aa26c4c047008236226d3cda72ccd367e0aa8e81098e367a6f5c70b1ba937166fe8de1030237126dac045008636d26d5c155098e36aa451c645114536de0358065095d36c66db8deb026636c26dbc131027a36da6dec2830ad615bc0f98dbc9e9f1b0c48a84f524c13d0e35e92609c7711c42534c458aa231142a9475d9c760c72059c7450eba02ca7a0d08b1fde060481d4e9787aa0f7c74b4f35a5364f2c0df802907493cbe7a18fef030e40ea794c56b0de6105ca4c4f258002001a78ec6c3063d3c5e727929d038d3c267c7911b05864332764c2091d91080e104820321ad3c162d38dce963f5584229896f06b91dc68c590e322fa57cc58f440f8ee2461a09ac40f02693bae77584ca9dc30a1ccc94a3b9f5a28ec8e14ea7a3763eac26391a69b5305546d484c71d4d361eb818d87107938060708ee0826b3ca470081351ed139267248f05237e0f848d24f079e0e42d41ef90a49e0f0f8c1ee90a69c930f8c7834a5394a639247844ee188da3b82784d085027204f47be4f0787ba0f948d64f0587be0f9c8d54c35986a30dc4508c329ddf17247794ee98d524d6491447e7841e49da1b9c3730fcd2cd68628b349dcf3b74c4a4ee187d612b276fd18709ae3fd276ed05f28fd35e603b8d789db332dc2478cdc9dab06cc30a824493c3125c4f04ecf851a183c7604ecd892e3b02762d30b23c64fca684c6ab1a113b06854855a9caf1a1425883b50d56205c94b8e5699373b0464d849719ad3b0624994cc8ee3460c2aa90908b9f1dc49be43a38d32173c1d14a7794ee2ba275dc27f16053ae601483cc93f31abc4fc4eb18c66519a756c27f044608fa0d2c699034911961da87fd109211948bd92929cb30ed44468e59111512ae25592e69d47034cbb34ea18c1e0a0411182429d3b089c1158a989d3356ac329809b07fa642274ad90b3095172e15682ec877f18f41df85cb3005040608097508b9b07842e6976e91b308ac46c4e93828e55da748c6ed054a1a54a784e6583d254b272dc6ab2a5a659cac14e599092205c72bd8212525394e20b99409c8f18f4bb74e45864e225271dd75f064538a6584972b1851028620e841b014200aa02bc69100ad092e306824a9c4f044c26f4e1bb3d2174c4a683f90905385635986992b51381e34a986c9c0b1abc15388749adb35b48a84de39bc64242701c6a7183d08ce11982bb0355031e02080c69ad735ac8904c199832427a6f1d15106f644b2650cca11bc537067038dc09c03103c7948f7c9bf700bc3a387651d9e5f926fbd1c7052e0d9ca1093e69bbb05541cb8ee09bb7471c6714dcd846a02626e3c99b0a6d36be5f2958e9b5b00c40178eb89b4b01fc03d8d649b4768345f28f17095d366610a81be9b2b5d4cd018d8784361b92613cc27213135fe7a78ffd030e41226b7d7833371305e60b909a834b3ac40d24d6ba2de43747aa8eee9acb254c3ed4d5f811e597c0f1802a9aa703ac9194275ad2a09d267bcf512096061c7ff41dd8cf21a140ee4cf38d6e2452671d15721360dec89a4ca18302371a264d6d90046132260ccc191f923ee236cc60b28d91b3636c86cd0d0d318e2878bcc987b1b2436a81472d61309e82281811ff103eebe580fb2bdd30660c08ffe982f514c8234a7d9cca125c2878b0294db0acc92a4a4795c62c8c58c4a458c42610a45fc6d10d8a1a1a1c5c8bf32410dce1b9838a94831adc254431983d20c6213ace4f04e9281e1ed91b092f7022c0448856922b1a6cace45dd8a1e309a1b0c3f107d60e520d3c20f034d04168cc91930aaa4272077ce730e5a25ec07781050bba2f1c69e8b1d051a0d8448a4a018472191a48acb1d1a6628045f045dd820a1c3c31086070be60d842ee8bc70dde2454146835b02f219ec34282b5057a0b44bff85b3142e1a9c3548c1e922b347465f8d2f291e529a082cbc70e1e188448a8d07190e348469e8d3319862c7411386470d220e744078e05020a05e248ac5dd122a089c503817b013629a2503cd1d1482291465f8d7f1a5d) (q (ReplayFast.packedGroup 6 0x32ae90d8c938f9e38e2532d92123c638e24a5c72b129526c61438d972a65252e6548caf0dfe2b7a128c72b1961032665780c91956252c9c988910fb20e040ca8ca8819332bc0648c5116aa252c4d88251064a0cd4b778baa936316cc6498cac935f480497d8a6526f9094634c84cb04a232c47288ade84a3001c65640c998a22d5411589b1135e300c153928f0f8e486c93d883f0f9e397465682870c5a182cbd38251325223647b08653065204f406497629cbb300c5aa972718a139363958cae9c7f1ac4654819521161cac6d79171193645d4c4085429c7753d44304e39832a5e7a718c227054a21fa70bd3c30a3d384e76c84970926327253bd0b130f229dc2478af704fe2d8a705c8a5035a1d626fed3d7051a4b92429c89910a537e626b91629bdf4fac0884d09a52234226f4c6b70d36311c4834de58cea0c6a6f0c6b70d36311cac14ddda85229aa6eccb5d17723324b948aec9bab5194ae592549b8f158434982029b8b258ccbc802a8bd3158c2f44dbd844217e430192db1c6936ee96f8bf49b6b3bdcba74db186be24426d5c5b332fd369e6d392129b531724a064da790522274c904da59efe5fc26cfc6ef0c3a06926cec60d0c362caa2d4d3650b51362676f917e9afb2dc41438d2a9ae733d41438b649ac70884302426fa77a09bc336400980123d3a6afc0091e2d356e0048e928d9b00243664d5980125aba61ec0091879355e0048ed299e700246794d55801264ba45fc009117d2456004891499430024af740fb801203ea472c00911c909660048258988f0024b584479801211e252fc00914bd309e0048fb0864300241904b7b80123c4a556c0091d1d13e600484f8948b00246be466d801219b251ec0091c7d28d60048aac8077002401d4a1b8012286a01ec009007913f600484fc916f002445b4435801210d2469c00911a524ae004892a91270024449430180120c024a1c00912851d5e0048756934700244d149ef80125f0a4efc009323126f6004925e8d970024365497d80124bda4b3c009299509b6004826c921f00244874091801202424a3c0092d1d09960048264859f002416742fd80120bf2168c00905a11226004848889ff002427f4929801255d2493c0092aa52426004890892030024ae146d780121b5a21bc009086d1dbe004876e91e700248ea48738012259a438c00924cd2066004927089e7002427947b980124972302c0090c091a1e00486868ef32ba496f8ab6895712ac9c7475b864a64ea367c12b0252007c03a80bc8d07008c014841b12ad1a064f798308cfb105cbd746778012306c3ab8bc08ce3355480e429b90c20a6ca6246679d56131c47942d3a54e00241694659a79a42f231bc6591c26309a2ffd52915a917f620b98128bf72374a6a8d5a8beb002415795ef122117b61f7933a8b9f2e3c38945cd85e60de22cdc6370b9d163610e8da48ae701246af456f9b8e4bf22b5c68513dd03b60768e7e82ab08140aa45698c5a4a020e6c6790399115629d8a4488a318fc2e6430f8d222402178c3d70b190b9634d877885331af48a942418c1a199a101c6af10e5074e3558818833b190414c4155864a3e82053c63d03a502960a2958e80b314fc2a8405581da0fdc4de400980b20024ac8805480b3002402a80eb00b238e4a9d892680ab029402a8e72814b015400480a702a64cac004816902ca1a0c2b4856f0dc249540e280a4814f015473980591c7245a402a868300b200240b2925502d238e4b1880a58d0649546ee8155072e38c46ce8e0b1ac667c41878e4c80b30154739800902a24cac004816900aa1b7c737805880ab01540018fed001101560048163001205ac6d440098d0602940ce82f105ca02940ce82f100aa1b7400498cf2cd6013402586830ad2677c176938d1252251c6238e788013029473982f1033a029434182e5014e015493a819d05e25444d0b8db52a0a1b749b68db1014a05bc6f780090842107c0aa8e791ac637641f0844c801306741789511342e36d4a8280550dba4db46d88009014a37bc0aa8035072e593c3a2875102aa39ac6b182411bb1029e0528e73033a015405280a7084211040ba40a78ae60bc40ce80a500aa1b740aa83970bf617b422899df014e1ee46ec8def1b3a39347058e791cd6080c22a856a8ae70bc40ce99df014a4e3434182ed00aa0a5c730826113be3b9c73542e5b3be0ba2053c0a71e590a768658370833b015405286e133c1029602a8003014a042e9109555053d029602a86e1147a05c402a80a507ee000c08580ed08421104b05955533ce146c14e81490bfd042e02a800302165554d02410b80aa042c0b986dd05e205541cb85690339042e0b98055014a000c1fb8e890ae502960aa83970bf61a042f6870b0bea05541cb85fb0bda015417882e533be166c001800733063d442a480a5032a05542b4810a814b1a0c17680a48b370bc4172805500061c2c0aa83970bf61a042f685fd0b3617d22fec68333be0bb42fe8e5c8b3755542a994d513bd0b9602a82f100061c2c0aa83970bf61a042b485ed33f20b9492b859b0beb14e46ea459b80aa001c2fa85fd0d061c94a7d8273257a36f2172c6770ce20bc4cfc8155072e17ec2f6870b0d021a0c176836705ca43f46ea45738cee19f428d99e7029225f22b5c59b2d050bc6370805580aa38e48b482f100aa) (ReplayFast.packedGroup 6 0xcc232dc60b0dda18b411586690df6196c32f88c326fa02ac3e3883f10ae612c1fe92ae8cd308ac31686ed111a221493d883f243638d4c25866901561234bca4e81815639fa4e1c69b13861a1a73fc48d272939e61e394709ce71ac4a5480070dc939be3068e6b892e399674a88788c97192c1744e618d2a609a72ec7fd04964f0456a48a9b27a22a4728c62b07fe12442314e4da8764f1271fcf0b02f138ee249862b1d9d37a6306862d050e3b32284c62709265ef42844663904e226c331851e8cbb101432e4d41a1364ce48c84a0b8c52183c14682272d0e29a44318e988cbb056c91588851a8263443e4865d2de127a62128ea2830b42640c28ff881fb1a6c9f589e906be0bac37a8de9066a0d7ca5e86f519e603f4a4886b705d61a6c15a93eb141617cc11a8c470d420c7c1c68eef14c136160ad857b26663612716c205041219423afc6c30ebe268a705d2012b3137fe80081871ea537e639290988123024401c4df182f205f46f3c0e3033537568398f37030640b26abc2230a4533167fa8181212132be9e394c712971aec49444f1929613c495e4cad8a8e001a226c629089a4ae2654c36f1cc9329e1da81d29443160c26c8d5685a303e409396d305a10bde0fd82f714411d0e1f181410e8531460019220988b0b74b4a4c03829e5c1ca3280f924ea498c27289149757051cb5a447187de3c142d38eb884bb11c412e42d189ca0b424a6c3f91be1087610e894c96ab37e48b5484384460a044214ae78d36263a56fc0033275283ed0995fb0dc9283648a82ad1bcd26264c48be493eb205ca25494b92524a2a167ca6b0d32163cbff82cf1bfd24c6494812a91873c9c9be444d93da1132270c4e1000d2306c2d8a60917b5ba429e8c448ef31ad44f7464b82e20bb22cfc4b518e9149634598d08a47183c14683b18f2e20fc7054115978e178a059c28d0166065457140b3851a148c576811507622b842a384b901662adc299891b154614fca9a8aea87630a34571828d0a462bb41d88ac902b6149439281950b3e36bc812459f851a0ec42918aed1592056c292872520a6192c93f87788a4b0a342918aed022a5afc56e8ae3094e124c82243b1851a148c576811501662adc1438a8d0c8609f41b692992d122b742538ae30926065484c88b12fde45541938aa2822b0a34064852315da1cac575943915c502ce1468287151a02cca108ac881670a341438a8d0a462bb41b797990de2230c55180b300130cd400440b3851a0a1c546852315da230c5518931121212c4bcc836f117a2304148828f019207340e481e915ce189c2cf84590a922b8c57081951cb60ec4059888f0f9252ec3bc40b390521dcc29281890316102c08a80b28b3f2b9c56e83b50b3e2b841e8904292630dbc35e815b15c26214c4080c9000e2b8c56e84a70a1e641a461c28d0a462bb41438a8d06de1af4321827d11864f746df815b044217842f38ae12ae609dc139988531022b9c05581c901922b741da999b2525230e146852315da4c9c44895330ef31cac5754523851a148c064893115921de45518763156e208c57084b90de6230c8fa8add25ce225c1148aeb0a7e14dc20e841b0d2e268a3b1c2a50c520c9cb9a87631dd21f3cbdf4779851a148c06487790eae2b84498882315911de614689311592148c06488c3156e1de415388970d6a4bec4a58ae1097236ccca98aeb136714fc29b494b82b612d4a504931851a0a1c546822f126227d41998ae1156e17149f58aa292630a341438a8d15d660445519533110a4784a1087788a470a3426984dd20ea283457544dd9262241c29184dd06c61c44603888106662d5c2a78287136524c6483852309ba0bcc3888ae32e56505c5d74907a99e0322440c8810a7e17cc47e45238192533c65f44dd929613742918823196d148e06484b312620d94377853f121a331457485610d225f3460582eb15d203242598cc50d221584be68de9181513764a585230192137435392a1113e1f6444b9201113620fc3cb8ae3137e113226ec0c909661a9c950889f0fb2225c9008899102e226c41f87971262143c90f84dd075e113474685b30a7e547c48685eb0bc6600c2da8ae68a47032435392a1112e4b1c44c8817113620fc4a5893106ca1ba46c784b315c64b7490f8113075e148c29f890d120e178c55b85610d2258a2291cd8f15c60324353871115c2148c4348add1c5a17641fe848d30ae388c546493181921a9c5078bb52542226c41f89311b1e2a8a498ca0f01922ed435392a1113e1f6444b9201113620fc3cb893115461136314860f044e29a4146886b114a0df4329838104020f9409e844c941f3224064494b81921a9c62a81950e2e227c3ec8ac92f3e315a128c12b01fe3752064cca9019232c46569921113e1f6471c8ade819339344a58c511952065437882510d361bdc0648adf0d6238ec601833510420dbc40c95d9188e471c656828d20e5252e12897ef12962d52128cca904a232bc5078cb1194e2eac71f8d8d180538fe0ca8bab0d1e2b7ca1092e316a9329e5d58caf18a203240ca800d18060dbc1b38e3e941f2eac1288caf141e31441148897324232b2507c251195e2eac56f86190d1e5c5cb8c8b552842300a4d9c297225909465d58ca9136639446288a0f194e2b7c6568e390f9e478438c82509ca30a9456f9599195a)))) (q (q (ReplayFast.packedGroup 6 0x4fe42598bf711161abc08c87b7102e0bec26f8b9f075e1a6c33e957b033a24c41df83f90b2e2b52039cc830d62190c9fc888d0ffa01ca125c6312f8a088423240738496675c039454593362d442a28b4532ee4b9c44d883f169626845a6454593362d442a28b470d4e1c5c44f87d9169a2d2c71c8a8a8a8b266c5a889a30a8a2d245a581950e32227c54587d92f3e2d324d1d1f513360ddc5a88b490ec22d3c3dd992b1685266e5a5872b169e2d340ca868d13352686249929f1515267ecae9952933737f454549978bce36fa33dc67b0cf23284ac9499389ba330a4c8c19513c1263e2498c00931b51940ba4983860624724c0cbe50a3125fe85c90891ebd25ee12588348af7125c97592170af525de9c796631c2d0c66a9486df06310d860f2836092e71b0c48a496f89ba33424b5c541141525960c8933d0705197e0ca8e391bfa1f4432f8e0a92c7521c1b6835692c30d8c13f422583a208941da884b109a4ca439e96de92bf0d7c035495b9ff61c9480949578c523a624a7c401092e3952496d121123f1c948964907917e0fbc36885a709ee4ea2481c5f90be6038447948f7835a2292473c003119f05245bd48cb851a385a463c8713081005e00b89c281fb005c07e48bb802e2b9a459c0171b891a0600b86808d07005c34148af802e29b202ac01700a9216600b88589157005c58f456f802e15ba2dbc0170b6d03be00b80ee8ad7005c2b548a7802e403a451c01720fd21ce00b8f1a8f87005c519471b802e2ef22d1c0170b451a8600b8db28d3f005cc4e4667802e268a31ac01713f916ee00b89f08b73005c3504551802e1a7a1dbc017076d0b9600b82e48757005c1d54501802e275a237c01713a1112600b844888cf005c4e642b3802e0aca221c0172d2110f600b89aa8867005c4d243a7802e26821abc01713350c8600b899685df005c4c9427f802e263a0f2c0171319061600b89808223005c4bb40a9802e25ba040c01712d501b600b887280d7005c4b24069802e258a033c01712c1019600b89568057005c0154063802e020202ccf012289013e8cd85552329013600b92cf29520f1c13581e50dba140425e8f868097124c443401d887e181200dc6291e910066304995a802f061402c806300ce06141d380190222019400b801b06c605f46e580a88037012c00d801d0e220dd2025c185003601a403383a7067e0d5c025804d125a0c9c8ac404d8096061400e83a7009a22bc2e28c890b72233c8fa88ca809b27fc00e404b830a0d5c00d801d00b20194035895f095e25cc45980498c42282a00dc06d030a007402692d1112e4b1c00d85410a7e27049098a148037012c024806700b2563c00d88dc809b0164036801d091a658c968401b803a01b496888972402061403380592b1e10cc388854f0d2e154423784670c5e1bbc032804f009a006400b801b00d201ac1d3811102f205dc38d843d08860c8417782212ada000c265832504fd10ce00e862f0dde1c4402c806700ca013400c8017009614fc1d3811102ee1c6c22184332dd222f4a1f846f0d0a19e49688321063e225c1108325240209fe52a8e931b7e09fa036c06700b2563c2dd8049009628fc46e819500da28fc00e8059091a287408b873b0ab516ee032804f009a01acb71863d095909fe13f892b133e0a3445d43a7874e01622dcc05900ca01ac256427f9156239c13f891e874f48dc6db406d803a01642469463032a18d4317855b13d620bc2a291e1074d018e2a08db6807f1b846f1401d80b2018c3338a51091a01940358a81095e189c00e8a85246e1504310895b11fa26a447b860f051a194cc538864803b018c540862700b2123430587c3003a298c3b4995a803b182c373841f0c4e158c03188a700b21234027804d007e00740248e8f2dfa10e4ca989c7111a223c4bd883f0e76194c327855700da16e42dd85132a2d1f0e0318a810c16016424685b30c9e1da63e188648ccf01940358a7508b212b217bc13305ed046e3b487852aa2046a1d3d2d10e2e1a9c501405980b21bdc0c2c72d00c7240c392806700ca066c024804b0bad01660c2872b00c6240c02c8a81120e28941d387bb139d0e9e024804f074e150491b8d7711fa253c48f899f090b0a942cd40638e56018c34b8a51120e285474a94331b4e2702031c72b090a018c4e988a280c7240c333890700c6153c2a088c713b5241e29f8062918f1514518873f8e7e484a451c66700ca013c0268049009601a4314829f114622ac7f18f39118e040cc7648c79206241c2a28187132226e2333c059120512163958493118e240c24b806700ca013c00c801d0092012c03589d313b6241cc908545112e22741d289b903364b1c39d84b50a3e4e64c3e83fd12fe199c6f78484918f27dc4d685410c4223f44c18a0b118d274e2a08062830b240c53c8a4d0e5a1c9439089d300ce0194024804b033606124e9c04f0092124c24b89f32036274a02cc05900c529d6027804d13ee29d431e94689d335a1c4318d8e9bdf17e46f749038092012c48188dc9d2f187cc214e958e16018a749c8af051a253a22ec45d2281252e18295cb27de252c1ba4e178c5663ba335c4050cbe19ac70b4e8f8c3e3bca746d0871fd6060481c4e898dba52a222ecf3b08ba4512454c0b111512da675d8b689c6b130c343465b850e196a334cdbf251e) (q (ReplayFast.packedGroup 6 0x458414b809d03b206cc30a8001011215c42b08a290a822d44316822326ea5d6408385b315aa434c633926d1c8d041e375810683b3000456d808914522cb437b872c82bf150431088fd192d02b60af80ad14520222056c08902be1bbc04e80010ae2360464b8adb03ca0884bac8ad5015a319c0ec985c83cb06cc45287950fc61eb46b8946f29fa60fa0ecc609107e232c643415f813a00040af8c99192e182425a86eb15b6482c509888b0b6616d456a86b30c7e54a42d58bff13f231cc1e38b2518cd057e0ec861102be02742b88d8128421bec44587ad03ca06cc12294fd1839091649981d883cb18445928afa83b3057c04e8d4f19f25084626862b080a15c46c081d91a9a18fc59681b326f253f42d987af30061ff41d7845f092634fa0eccc4d054612d42b88d810ac21bac9ad85b50e9220eca378b2c82bf027425a85711b021584375942102be353c5968c4d054607646a68d7126b65dea0eccb2d2bc21584a5482031a2d057ea10809d0ae236040af81b32416223444588850f2e4bbccce8c4b23b2179c452415f96562b1ca9988910fb266f458e409d800202245f58ba7013a2f840af8621032a14145e18e8b271d057e5f08beb17da2accca9815d912204263ec8e38813b2ce40008ba717d60224559822305022f8404e8a2917d902763168609096a15c46c0856132a6540c8f3888d110a16cc2da927f178649ec9778be704a652a44cf8bce800302240ec809d00020a345598b2d24560a348b082a50dde188458e8109158e0c9cc724109a456218c08485b30b6a5eca084c60931f62bec20686450c0a088443f400180022f840008ab301120274008d22b19250006044809d0c1207642b88d8102122cb437786210a82004400081ad02ba0c9419382c3158e1a5c38786b7163a057c14b8a9d1f26541c52f97de82bf12d4b99922b1012218c26894c9099e385c1cb8b070a1a2bec48281e50ebd057658e922b0f9e1c12000c08903b2042459682a5013a18241a085711b02057416580010af248ac41d415d8c121ebc3d49365243615dc43c85b30b6a2a7459395290f562b1a000c4c70a820574310870f18a20002084c0892e460272000c3670a8204240ae80012aa905768a3936b21e504260e3829f21a502762b88d81083e2fac59599db14fe29ec1528615044e0b2404e823f0f2a1e643f187ad0e7647ec1658d3d098e156204ed8a9337e089c15284b50ac21bac144828b08562104211839b07321ebc3d482450f2e486c3a481091daa4d4c1a4815f06aa05743a88789013a1cca215c28b05121854197970f048a1f1c1cd85c683b315c46c086112fed067e204840b0e5d02760ec819e8113220c33e8693013a02244ec89d515da316c30a81b3054a089c21584cd273665f41038245021260f416544cd854a06cc30a86930f2a1e643f187ad0e7615e416584c7059215646614245844e06cc30a87450ea21334b96824483b316540ec44cd86aa027a0afc227054a06cc30a869311de25a40af809e885716f46684355810e102c331409d811219f457681b30c2a12d444185b30d2615c42b086eb013a334c1b18cc319a216d41468ccd06aa303caed94fd0d5e1ebc658883f2952385c652435595da0d546ec879703631f5471c409d95da19f40d986930ae2482c446888b0f2e1eb46ec94fd2842303a044c8830cfa238c3f788f511e20e7430984010d2615c4bbf892119e2209c41281b107ce1fd4406842b084e133406987410e9e0274044864733b51fbe471867d1106529c1ce86130802248c3f7842a924723c447a839d0c26100449187ef084d248e04381b10d260f94069809d0ea21d1426698011011238e640867c9107238c33e8883107651bc576488391c619f44418c5b267e101465283fd1246303c9bc8aec924715c449183330c4624aa491cb5d26ee2bb2441d8a915d921d674495c4899b12d41ce89230276133233ecbb917c24a1c5f54663896a089c15296f70691185e5f084971771167e3548e448b331b0c13f45178c5210044a7866280cf019c3024505881a24aa273c3dd13d1119620692510c0901ce28286851e39013603985172f321cac5fe804d18e21abc2328119032a20da026c72b00e60134632841f08ca139c35d8643192a167c975897b15a90136395807308ca145c35d86430e5216640268ad50b3f189c24b860d032a3b041468ad88b3301cc2cc451780e6145c2ccc72b1929145e38e846500e6190c28b85470a921cac6388c651cba20d4c9845178e5611940398c7b0a2e31c42a58c65032a38ec56c451793221196039872b190901ce232841f19061a340398c5f162a18ac87c8ad080e7107c232807318d6185c34686bb0c861ca4bcc86e7009a4fe4446888b110a212497785170972484c63a451797ee2b5435685630b32145c3698943137a0a8443a88830b3d166635d8c830c4e1bc4c2483af2d9216642d985b5059e31fa30bc46500e631ac30b854b0a8e18c662f8b2518e9119620f8465162a065430b888688cb01cc23285490a9631bc6348597892e4baccf5883088cb5e6435880730c2e1bc40ca846527f2221c4428891091a125c97787d918de47744ae8ba3242631e426fc4b93142005a232c61717f6125c4434073a7f201cc17dc88f0e76653a039c96d18ea0bec0398c5e85f71ac426986430de2107c2a484172f32) (ReplayFast.packedGroup 6 0x39b47348e771cce054c075894d10b23bb470e8e4b03ee3822046c05b1b72010c2b3856502c235846eb808701ee1cba02dc05b28ca366c0468e6301ae131c73640d780b604da046c05b011a39a407280d71bda155409b8e6c81af375c02d94651b36035c7178d51298e4f1c0138025003e03fc0738e7701da03d472588a30efe070c3b280f081cf016ca6384d3028a035c717808d1cd215942b18561040e0f9432685c1109e1f9473a83bb09f6399a072c05b28ca023473480d71c5e158c2b080e5298e4f1c07f80e70fd21dfc07a8e77040e0f9432685c081eb007c01280271b3635440768e4b114608140dc81c31c11039e02d80e5278e03fc00f8025004e531c6eb94651b3635443b280e71cee03b472588a3038603c6b418e0881db12f436640e7903e016c07294c709a651946cd803101ae38bc0468e6901b2014c10383e50262145473640e581ae38bc6a88ded06f6397c72588b705e9023602d808d1cda0fc49459465004e5bf41d2843902f902361f880d71c5e03d46f6808d01ce051c07240e780b6519403180e702e903961bd8e4a811b07d403d807701ea37b41f880d71c5e016c2b38565024604a4a328dd7003e03c407f84d31b3603940188e4b0e36254c73b8e1d07ce011407689191b06023439740f587e2035c717805b00a6159c2b28145139603ac0fa8dd7298e4f1ca3284d3003e03c407f8d9b00620394725871b12a639dc70e83e7008a03b46c180cb011a48b2076c5672db223fc73340e59b36007c0fa85630ac2039473b8217129a382470e82c32496092412780bb1b0503966cd801f09a60fc46a885650ac60f9c07a884f10a21f943bd83bb0372399c7388e090d9610e42c340d781ae39c421c80ec81af044406b80e509a604746f68e691cda15541f18e6d00b6014c2b285630a2a20743f283bb1cce3bfc73a411d80b63544013811d01f239c44ef81750d325922072c1111bda03946c181831bad03960728d61011e169472f40e580b6050c08897ce81af04446f6813b1c9639a402d8d5102920fcc06b8e77027e1b5c09340d78292035c02d80530ace159410483e5025e382410980631c1e03946c18d61008200bcab1808502621cbc0788126825f082402d80330262050c6eb8d9b04f206e2088c13b1c96016c0ea8e6d07e6168c08881331cee3b241098e09257a00cc2b18561025e04c440387ea83ab03a40a2813b1c9639a402985670ac60f8c0fc8f9700c638740fa821b0426011473b8e0901ea00cc4278855105a01843c285e5019a07546b08d83049253720fcc3e3028a016c2b2856307ea0fa473b8e6701ea5b6c427413b80b6354410c803c826f231473a405b80b60c1472f405b80b639b409d8d9b026e131c73141379c9604dc70e81fb05e6159c2b181d70f0e1dec09d8d9b03723824a4e805b1cda1e3c42a80f51c1a39da0dcc5670ac20b0c0dc413b80b639b472582f30ace158c09b8e1d03f6075c3c7885501ea39dc6a8813b1cc649d448e86b7144104ee17985670ac604dc70e81d70f0a011402d8e6d00a600d41ef87351ce205940b78ded019e358207ac5630ac208241f385c280b7016c07a813b1c3a0c24725949d04025a54704413b81ea07ec0fe8e4b0dc639da07ac13f02760bcc2b38563026e38740eb87850f0e011402d8d9b006215946eb80f50e62021c6b08ded1b3600c40a480532eae009c0bc969f1cc63a7c73480d707ba1cd209fc4eb1ce904ee17985670ac604dc70e81d70f0e011402d8d9b006215946eb80f50e62021c6b0813982d239c209bc3111cbd04ce1068110826313bc733804700a604bc1ed9708825f15942b184d309de399c1ed83ba80bb07e40fe8e2f0b4639da02dcd511805014e2b3856300b6014c6f68137027a04c46cd8e4b1b720174179830924ea3874a9382b880bb014c6f681311b7204dc6cd813d1c9604fc736812d1aa20b42029c21d00a6392c09c81331b3651946dc40539bae0c2c6cd812f1b7204ec73680f500a6014402d812d0ace15941a48d6101c6017442787850e5e02346c18281053e387202ec6e31cee017402d85630ac2170a1a4cdd70616366c09d8e6d0dc639dc07a805300a2017402d85670aca158c2b080870e6221442e142b98ace158415c421d843a39b409d830b1b350ae616082dd05710c2e0b28e70843b0bcc029805100b6159c2b28563043a36e40978d9b069238740eb830b0f0d0d2610e8db90266392c1818e5e8617375c07b8731010e0b2e0b08d60857306e4704421d85e6014c028805b0ace15942b1821d1b060ae407880f91bae366c04681390e62392c3c3830903ae387215cc2f300ba016c0968d510ace15942b195d9212a498c26984e51cce24541dd87eb0f1a075c15c421d80ba016c0968d510aca158c06e821d2bb2425493184d309ca399c48a83bb0fd61e3414f82b99c3a0c2472592750272366a10ec05d00b604b42b385650ac6009c00f81211c8603e405e82491b36116409c8e4b06120c2c70e81d50f1e1fb41dc8e6707da08746b2429f8ace158c0ea81d704920bcc05d801f25150a0606e820f061255c44a8857f298e57ec3f395b084a71a346fe42458b6647220f2c6c105721a1a0ecc06f2b1a28da0afc2af1175041e260802a815b089cc43409d81620a1c31584931c2e218c3ce87f9251a5152000c00101121cb40af80ad0e5a))) (q (ReplayFast.packedGroup 6 0xbde1b183650bc6299463f89ed104632ec17b86210a76282a1a4c349145232321a4c2a5048732acacc4237851a0ec4113860f0e16188439586970dde0d2469281390d6e0eec6778243077e491c1ea83d7091a55749848237167e1a1a1ebce650caa5fe45bf42438e56183c14682271a4a0ec409c83bb19de0a946a18627048612343298e0b10c9090e11382a5051a183c3a9809b04861e4490d959887ab48ac43143bb8c56124c20285091c2e39946a1886316fe47343fc98de86930a3411382a507aa0eec31383490f8e56621eac3c31c622dca1e1c227051a21e431683490f8d0eee16080151c6234a21dcc2c110460bdc38b853f241a1a9c68543b1864e56821d6c61d056e5b24777406f83664d943cb946f00de16cca948544856f17242d79695253508de15b85bb046e0f0c8e643a7856a166200cc5b5256e20e400c439f90f22a721cdc4dd18b50e665648acb0c424c221cad32f27690d560ad8af4869712dc37591e12ba2303cc5e8c0a85ef0bdc5e9404993da012426e423d836647ecbe4823c8693183c1d8430b8e562f6217bc5e318ee5c3c90d87cf1a3238e469142e1804a007c03242d18dea0b441bc82b506b617cc2fc860311e6121a168d2071ade17e43018486859b05bc40c8893046200aa165c34b266657a215cc129025601ec013802503d604ca14fc0dd235d0a06315929e84f74544392914c84f301342a241118d765cbc0884277af4238fa136d2f301ba030405d8641012a61fa131c64325310976840903703063cf212ccb551fd5087681c8f3f0306421a10dcbab1fb90866272897284271a6c166868684131b7cc01405980b241f2100d5ff3362245a0ffd04d208a193481641fda3f6565476a41fb892e308a0fcc41d005502463228090827330fc0fd81f918861c84392872b186631043be81950272267c610413983f2310cb5f95cf182a30ac04e8139326e2cf45fc97ef172507ee61981f9188607ec3958c4083f707e462186b103f607f460a81ff1856105c0fc8c430dee1ac4b4586410de20dc421986052dd2188a0ffc1f918861ac4305855f17f2521c59e86ff0bc507f60fc8c430d62182c04e8b3d03f7521c5fc865f0bc507e60fd85e303f22fe44f68c090c4225aa0fcc629186607e462085e3130a0a3443198ed145230220fdcc4103f307ec0fc8c2b0d1a47d461086a7291251ea0fcc1f917f21c4438c889725f6505c5c9920b0bc507ee60a81fb1856522496441fb982a1c443468e4d117a30220fcc1fb18121a340fc41fb8e22343c61588bd1a1e30acca28c210d4e1c5c44b920125f639ec2f141f991c24f12098c2af25da1a6c37a920906b655a431a860302621c9c34341f7a24a0f6489441f586f249920eac2350055070e19e810f122106e639286db1b4106de1188a4504da09da0b7c2b73149054e69680011a8d053e6ee83ac82933dc481884c7205d050e0a88912827f0b0c11d8aae809f1234027909e81130224664413b8b6a285a09cc66b246104deb838174826716c4b8d85ac826314a4032412f84b20a5a093c4bf072904763768e0480e71b0c03941118de6137a07fcfb716d103de3618a0c81eb1bd42fa408788fe021a079c3f529f103c63788cae81db01dc2c640eb8c02240a074c67912c5039ea5492cf04220f1c7448503062218f4245826b03d61afc98e80752ce903963558e5881c71acc77540d786da09ea06ac6791cad034eb068e1a818b1c34131408d8dd60b82043c0df08f102163698a1a80c30514244405fa4120af49e3405d8cde379202dc123025212f407f894280ab097c953405388e619b44818946806b05dc16d817a8063375c01a8e6300620fc402d8db9030e39d412e8d828063021401a8e63006239b41f98e6900b636e402180530ace15940a98dd701ee04e46b0802f01a6021c398872f0e9a01546c180dd00c607d43a083d72d82561c733405580b6061c6dc403180b636e401880f71bad00c673480611bda01546eb830b1b3600c402d8db9030e397c73a8d831ce20f8c4588e4b00b636e402185670aca1c940b48d6101a6021c17b87311c3a1dac13585cd13b900c6018802f0596366a02ac05b1b7201546c181871bad015673a80351cc6016c6dc84d309ae502c7334035806a39b473884c71b360594042403580ba15942b080551cd20fdc0308ded006a0e7c20f9538806b015473483f700c237b40a980eb00c607d401a8d9b07c20f5406b8e771cce1e1c42c8eed0ef6392c0dc8e0880ab15942b0805d07ba0e7c2128d611ce201840b48dec806b017401a85650ac2017c73b83e1073e0c2c6f6808d1c96031402d8db90086014c2b1856100aa38bc10380d50b0102361858ded0aca158402e805f1cee0f841cf841f06f638bc04684211cd1017e0a7805d0aca15841fd805f073e107c0718e69074e38bc3718e4b06f654e46f640e38ac2159402e805f011a0e7a062ce69011b10946b0816f1ce1017e0a785670ac2017c1ee83d51cd2399c1d38e2f00c237b406b80eb0f0e3bb43bd8e09036e08ec165405d80ba02166f6806180b636e40c08dd680bb1f7401a805d1cda131c0468d9a80bb1f843c680d70f9a1f7401a805b1b72010c02985670aca553c06280e901ba038c0308e2f1b06358402e820503fe021470e8e4b1c121cbc62280f31b35035e02d8db90ac60f7c1ee83e107aa) (q (ReplayFast.packedGroup 6 0x56dc68341d5832a4484996908a83670a341138bcf17c238e40ca87d50fae1e5c39d93e50136143c2ae848d08aa185a08ac0c7241a220408a8beb1a2a24341b2810305060dd412895b6822b48344ff8283022a24340814115818e48345ee94cf1795040e1b28dc2818f14fc395920d1102040c1608417018e18746f9957d022a2b5c64b8c830d4a065476285450c8a0eda08ac6ed054a075c11383430f8a4c9c44f92d11cc23452063c53f0e564834440810303fa04540eb82c10f16071c0c782a50d2e116411383430f8e4c9c90d93650f2e227c3e781d506fe06ccc5499bf23f63b541928327065a0cbc2d983e1018e0a0c26596b91e6107f634b82c1192e320c63781950d4e0ea438b82831136227444f86b726ca1cec3ec8a7106fe16cc19286e50a1a156208ac53f0e5648344408103082e0a9408a896f0c42091411383430f8e4c9c9b28797113e07f40ea42458a7e1cac906810303af2cac6448b02822b14fc395920d1102040c377841f022a09144b381d70e12168407788cf2ed9091615283771d3a0d0c993889f03aa0914164909c848b2cac2428a9883af259c384966e822b0a94160822121b20d0c993889f03aa04545959303160507561dc8d46822b0b240d9906282071cac20b853f241a040c08a864503aa0a9416081d7163a566411397230f8e34cc5e380150a4607d63138d3883af105c29f920d0206045432281d5054a0654121853f241a2c1c3228417076e143c30e86210bc635a4576855d10164f420eac53f009206c41db86210e0213720d8cc8915fd045608182a50a7e4834440872b022a01240d881db0b362a520d8cc891f6d045614b916106ee0454ad0970f044e0c943e3921b0f2e1f3c4528381035a063c78497072509045658e8a9d032a2972081c881020604540ea88810a7e483408181150c1e22042a28287052e06c439597c6836322042a28287052e1cac6438377032a41ccb558167091a125c22a839a822b15143168287052e0b043888377022a03348908d571be6226ccb9411587662b42081c103110206c408a81d58e562b6a0d8c72b190d0456322853f241a105c0d8936511020b0437786970e5631cc0ea8ad50d662b9422881c7191a06cc037893117fe0dd408c8fd08207191429f920d1102105c22c86ef0c520454b958a6518d62fdc959810311362b549b28d71013e18745e38d630a450456322853f241a2204160841708b21bbc5668ad10d2e62f444d8899107e1edca3c8ab502061adc56a81d70b6616d42f181150e124a6c3028d551b32393caaa86e483af191429f920d082e2d6426e8621076d040e16095290b66040c5668ad115ca62f42f18f450716226c349848d092e4d94ae083988207040c6c741d591022b6c29f8d71191a18741db4197a5a26484abe413d863a0c7c1bb826b2d4104eecd181d506b904462a38110819f1a9409d408b851a183c314822714d2255c4f695132b561f2cb91808b0b7e0df40cb8380819b299401b80cd027a128406788a10e161c2465e8a0b33dd04f60678037019a1284385870905ee04f435183d50446183c31486e90f2e20fc21688431d424a7c1fe863d01361234c4f413d8c521c4c39c889b008a1e5c4a483d5051a183c3148713142e3b1444a889b0b7e16f409e8797107e3a84751929e819b033c2b0828d0c521ba406682f6835f4b3c12294a8819b088c3cb8a831d4100de06783d5044622842b0860f0c52128434b81031b1e4a7c2d980cd035e075c0fa89ed006e52a461a8ad52e564b7c5ed889b055e29243bc8d1a806f27b43078629182600dcb9592df1776226c1578a490ef2336a0fac1d7019e040c06681af1b1e16cc34b83d503ea52a4a198c9e83eb075c34b80cf114250cc65e41d784921c440678103019a06bc35a8d8f0c521a5c450828d31da648444d8897113e1e5c93d92010fb25ca412a844d286607d456a81d71eb107d644d87972e52092438886b51b1e16cc314929f29520f6476e81d786f215420d7c69703ae06bc174889f0fb207d2174c6292452380c95041f59b1e16cc124871107aa0a34314879b0e7a4c9cb94885f04aa07242268e472ede317c5dd85f903e9075e34b88a10ac20a3430786290b9e2e3c44d8899112e227c39c91ef0fea1e5c40692010fb201141f49729089a06b456a81af17b60abc17483250706063ca19888109ba0c3c68d41af851a18a4c7683de819b033c0818d8f0b7a16fc314929f0446228414686e905e60f5c21499211136226444b889f07ba1e5c93d842d102e48043ec972910be657c12a80cd089a2b5447284b107d206b40d7949103ae2f243c286a712ca1cd21f4c697089e0f7ea1984dc87bb18a434b88a1051a226c44b889f0f2e49ec90087d904aa11341d38ad487af1adc08180cf07ae64841ecc629253e0f54146860f1136225c44f879724f6210c90087d92e52095431e844d161648dc5ce43d78d6e183c15a99211136210c2fc835a87ab183c1ea810330950f5637482f7044649ec94a845b32bd0bde44d9920819f128404fc2f7051a183c31483d5044e29a44ab968713da544cad5838106fa218c04580cf027a4a7c34b802f2866027c4e28eb487ab0f541eb888107b10f6e24b8395832a0e521eccda714ca34621ebca6518fd0f5617b86972866299465d42f785ee12821ddca5511360c9441f8d9115bd) (ReplayFast.packedGroup 6 0x2dcc6188e331cc234a20f2c3410d3a15c402494330e562c4c11b8d2c83bb01240ee92370615077626980cd00921bbc3958d2d162632e45ec828d044e0d940e58c31297a5244679810d035a3c3445293cb0f3616cc4378d5c8397089c146928f0f821f1c0d6883f253616cc6ae414d851a1e5443388a5321e3572066c11b00920334287872b029a0ccc61881950d5e66420a6c0490e5632e469684971626186c5b9984b277221b2066c0490199046e024854111ae03363958c7c815f0214383406fa99e005201bc33304b60a0a00ac0370e56005403f84d300de079426e8621015d01be269804900de264c08d8b091a3a03344f681f516da0ccc63a411ba42605344138b190b5234ba037ca29191231fc5688c8302365d64c5e8ad500de226a03fc0491a42000469940158e5600dc34b84d30c3a03f405781cb286628a4ab2807f1a7a2c7464381dd078600545bc407f89a601243778c8915a2320c08d98bd051a183c31486b700fe226c41f8759282206fc6bd8686815f134c5f081e509ba150451480ae83971a5430e869709a601244c998b5010a3c340ee81cb03f634846438d391202158c1018c3a83f701240a681f511ca31d20e5c0491a7a34740e58d3483eb01240a68e2883cb01245ee8bd1029a2f820eec69509a60124c6286ed054a322458e8d39044e158c355874b1a7a183c0d8411b990e2b445cf8c832e562fda07ec0491b3e1b149e540378e5600dc08d84d3163a01246909237132603f4bcb8c8683632c741468797107e22940d8992281fb2c7414692371326012469098b12426209c41f993319d603f469981b127965b240ee8d390c7a600a0eec5630c4e292411093ea836316cc2e481f50ca103f690988270fea0e7450094a6806f134c91b8993023605340248b0913da31d415786290d4e0d94389889b24f60d6cab485f9045e03f45b68c29334e00dcbf697711a35046e2699237132634f43538d3d00924f6468e405380a609ba081d08b229a0dec89040cf84f23152042c6b3075901263958085009222f2065d5211c7102be5cf8aab14162f72042c88102061cac04280af17ba2e7c5d78aab13da2f82057c0850e56220402480af163232fc69e8c83015a339a057c08500922204057872b0d2e032c6438cc3163a33acb87990b3265032e44080490c52032c94f886323c25a1c9738c5e819714fc44080490dde2b443b181b1157e12e436d841d0836199a042c049110214fc057872b094e032c04283752325032e065872b1102040c02480cf15662e9c4ac8bc312aa03ba067c0cb015e1182065c72b1102040c02480cb17d62efc5578ba3015a2ed2065c1950092040c44080af0e56129c0678085832a01240818881015e1cac34b84a70dde02141bb829721321e2ca868d271e9a46542a984b90ef2504487380cb22aa0b0c7d2816322e1032e87391330196054437083010dbe0bfc22191911ff2465c8838b95049e126a067c375050642641939155014335e49194085809214fc39586970dde1adc04280a10db5021602481030a7e02bc39586b7032a1a5c25386ef03ca021430e8bc72e8e033c25c89250006199c6ac97410712141a067c553217101fe35b807f00f6174419b86e515be146a042c1030d6e1a5c3778085038a071caf18ddf1f5e01ec0ee80cf188d021608180af0e56012429f81e50d6e0bcc12481950d2e129c37790612e66021401984670dbe1b742a991651ef63ddc26984b90ef20cbc6ac830d0cca141c7e390691f7605b43b3811b0c6e3b44783873483cb1a5c02484a70a7e1bbc3c5950d03f607f40e385d32e66473423385ed0aa607941e2841d0db507f63c599352a1a1a5c29f80490c3a5d1cc4d86db0bee5da413a859083f754343c580851e6a071a042c6970a7e0124377973308ce154c25c877905fa5ffc56f80851f39075e454827883ab47043929192815f1cac024813d02063b9c4408b152e1e4c9c44f853f06e602bcc9086db09721a5c377841d0836199c9988282815f5c3c993889f09ba6484057930319ad040e0ea88810a7e0d94486951f0be214c425c872b02060dd48bb41d580921cac2a984b90d6a1a844d9413d948e07ec56e849315d1045629686a081df089c376862b09260a3494f860f10ca21bc9008793311e1f64435834327ca0ffc201840707020aac15498230779033e34b8778818f559416640a79a124a4a050c6030bee107420d974b0b7602842608686809314fc39580491102031c0538aa1173e2e9c5328ba2814f0124440920d0dde48dca8f890d06ca0e6c2f585f30c0e040c1ba825101de04546418c8718d631fc5fb828d019a1a9c08c80cf0a8a006c7ff8fdf15aa0e74bad848d0cf60efc0538f191fed0456440923707360d94486810304a20dd408a870118e632349e8819532d90456141930d18dd03be56d8ad7159a265456840499102483420b80490e56045491b890d06ca178c081837504a214dc3c0813d032a03bc0ea8d6909ba125ca218b0283ab07547f6894483ab305c6d7919081df143453e80ef036736bc8b8413d86ea264c70f9968822b0124440872b018e2aac559920d154e1a9c38b889f0fb2227439d8899102e065420b850f28964b7490f855d153e044c1d7848d0a6e1a1433c94ad027901263958881241a031c08a828d009206cc486836502060dd412881d51876))))) (q (q (q (ReplayFast.packedGroup 6 0x32d447b929a803700fc01b806f0092021400d89b5136e314c0778c9c810b0124314862b0109006e25380491c26006c14b808c8037012400d8c5d13da02163958ce080370124709860f010a089c0268c7d1c2e2194431801b0fe2478435291b71b762b547198c76810b0ffc024860f0e56385c432886323c2021463e86e90e26198442d408593da0222037c049196631d468e89ed0e56348201bc72b007e01bc00a8049010a00dc0648cb7180a5cac2808bac806f005401f806f010a012401b8cfb1a3a30a4b95850117a100de00a803f00de0214024870119fa1ad404f80370a022f5204fc049185a2dbc1bc859f0aa22f52042c0490dde34046908cb91a5a1ad430d8497051a0214117808900ae1914692861d05ca18145ec83fd029a1f54c2f4057803234a4a5485b32efa177c02b4089809234840ca8e3b19c102160248d211972125c30d8c310d2e2dccc25886510c61fc43ce8eb11a5202bc0d78d25236e3382037c03f002a0124395833300de348465c8d2d16e6186c24b81952d5501be024806f1966299465b406f80920ad435b869700de258467d406f80921adc34b8701019a33f201fc72b010a01bc35b8697013e0ad401f84b5002a02244b08d0681131adc34b801507b6033468a4085807e5e5c01f80850e561eec25a82450729021601f872b2f2e321c6d38c8280df12d401f806f01121eec39580fd010a312c6c28501192d03f600a83db1a2902be30e8da88113022404fc7bb007d0226044809f0e562faa04fc06f0d2a022425a86eb00921cac625815301fa02ba046d1430e16449a044c06f007e021624b873e80df00fc30d8401096a1bac00a869700de1cac04286b501121a54046807f187618741d682a31a7a34e42b1862729a21ab42f487b30fe606b4a588238811b00fc037872b011217146d38c3681132e445f086a927b102166838c1f178a5cac681406f807e0054395806f010a14046d38d02810b00540428c6b13da340a042c4b5010a02244f6828d0c52027c5fb977d0d8e16cc2da814b18bd02266978c83186e158434888c8810b369c64180ad05c6339c73c8d3480df0d9430d84010dd634f46838c3b0a02321c113935300621f1c42b86470c56189c6998ceb1cf234e201fc03f010a02245d78c5506ca32fc0468c0726a64c9c44f92df00dd02361139491035a1cac4528cc30f2218a438a40898e56022434b8085002a032425a81170e321cec44d889f107e1f64c3e8c570166363c9cc87050b6614343ad4089810a316c0088cd0810b0d8c00a80c9007e1cac04280890a022ee2044c60f01661ad434b84b502be09fc15082b5057a0aec5c586a925be1b1c0468a1711362ea434885b324f601a45d894a90c3a2ecc4958eb1165d021635a815f176900fe00a80c90dde00fc0428697137e26ec1b18cbf01661cac66186292e56301c19982b5052e2d5c896971514aa13cc3dc819103260cb489481f70b25021601f801501920b041b1872b0d6a1a5c34a84b50dd6021404483ad199a033460780fd864e4e1ca6887d2819b0d8c15a827e810b29942e283a7181501be3958cc2807f38c462a872b18b6299462b4015807e005403780cd0e56021408580fd1322351a07ec01500de033408593b725de20bc395841f007e03f40d2cd6925d503f606686eb276e209425b89f9104e1e5c0429729034a03f46258333170d069614681dc82170054037803f0e56021416080cd01120054037803f0e56021416080cd096e1bac51480fd00020d242f140fd9656325c6a382a5337e62a42b08693170e16ccbe68c4b2a52352cbd487c52e1d021616080cd096e1bac269869d010a28a4ab283a3286607f407e81a5072e325c6a586950eaa0a9408541a589a60b041d1869d2aca07f41e680fd072e134c024850f0d2a1d542b6880f10122034977921b106621a42ab85e707fa177c246852315f62b6c711839e810b069434e861d05820334269804912de021462d8363006262d407e86951e1a0e5c480875506962022042c2c1019a12dc37584d3054a080c018808501fa1a5466683970d561ddc3aa420395da0a341d88c0f054a089c06684b70dd60f0c5ae8e33199a158c35586270a461a543a541a5819a4edc41288271b3a100420f861d058212dc37584d300921bbc0a6850f0d2a4f6c05794d1072e312c35b81a4829b1e5c3fa82c1092e395421385e10c4a189c1cb8ae5164e23dcc26410bafb2202201fc01500de053401f872b049e185c5f5403f8e56134c1019555007e38f41f983fb27961b841b2804905ce0594276403f89a6080c1b2810b0092153c01f4203802a143c2698203046d094670a92cc849f033428784b709a6155c41a8831107e4b1c9da886915da25bc2ef929e848b2c0462d42378092153cc55420389a60054287820306ca01240b294bd282e0dd42a7919a84070124285414d8e5605320fecdf30d660f2415b414d8a82053400a850f00de033446b923730b22e9a0a6d23700de05343958be2829b005491b806f019a1cac00040cd809203340a69237061607ee0248a290e5634b45898d252e4631f20facd29092e0a34c998d5d309633842d9982d2d3107763cb883f27361784c76414d819a01243958d2d162632e4692849727a2500c40785df107e4a7a066c0cd03ba079439582a50dda01245898cb9044e34b473781cb029a) (q (ReplayFast.packedGroup 6 0x458d411780022b62085c001165103f6000862281f700045be40ed800233b2065c0011a1902f60008c8a80d31b5437980bd09fa03ec03486e10dbe032c01b84db0e4a1c841ab8901194235e4d068351015e48cc2eb88db0182008c1399679041e616c71040cb800202f42a4872c817b03ec03486f30d921b5407e834d069e006c3418ca113de5ba406588dd017a14b4085811700021b2436a86df06d619046d19a0d0c0a650431180ed1b69045e36a86f301fa006c06580fb00d22374cfc80bc82171bcc07d806901fa1b5400d80cb11ba02f436499f9290e0dac6bc80c0819703ecb7480690daa1b2437980fd069a0d3c36f815102d6119c29a80cb0be20c0c0d595e306b2053c03c819a817b14d4c12841d018602f4a108d7881fb1f0c07dc00106ce01a206dcedb1d8e060476540cda33246342638fa68197244cb5981aa815f00046fb40818102668c2b7835d08361074056c2bd0055028e21f8da2813f48bc9cb4095881e38046c440698daa1bcc03486c9118e027a034c6d50de600dc034872509fa3d044588f2e80d31b5436480690dc21bcc4638b2080d71bcc25f881080d314f403580690de61b2436a86df012a68343b68ac1029d025601b97990dbe1b540358037012a1b8429e96c92b8e1b2437988c7187a02fcb2f8174812b1a0c3b68079246501ae36486d500d6025404fc17902a237c204ac6f310e2557a035c001042a1bcc36486d50dc21b7c396806b28223664b4a8ca113de008401297a50a5a557c61e91770e46357c04f80950b423aa4aff409f9b3200841e88d89013e0dbc6bc8143308d027e14b80c301fe38da04bc45d16c102560ba8d53116257fa035c2150de614a4035406980d255a46cc406ba8223282034c06b00020254d068d79012e1b5436f872d246618d4ab497850e4a14ac2a385493192481c01585f3034e162cbd283cf024e10f4b6b8068812f0004a2e8f652429025600084750e59023e15a9208811b0f941f38a0680d318d417786f301f605d2031d65f03be036c03181e32a2a5b3c04781250ae601a41b088b281170e4c26081f8811313ac4674085b2a627d444540839c2a2e6203fcabf000202240418ac501162b0c3058085241a2af403f96890abe2ad2045c0010112020c35d8ac5011614f455e808d1572152c561860b00fe49fca43815b1569023622c80851585022e0008ac5156e150c9fc888f0e76022c8fe8ab8811747d4041408980022b1456380891576022c55e808d0a7a2adc3468e4d23ea2ae2046c001158a2b1c0458abd01122aec9068ab925ce225c97d93f9117a2ada045c001158e1d8456240899586000456387a51589020e55d8ac305f6020a042cab90106223c39d849325d5020e0009953158901fe0008a89158a2afc3968083157a01fc4d88a9e81070004562860b013a065455c8417311a267c55d407f957e00045628a59032a2ad49f68501157501be0ca92e280af12ec33985032d5264ea024c0010ce664ec281802109723c0c04b804900ae150c52d851880af19fc04b80950c0a19e4394808f0a06020c01084bd0ce6187ccd2805700fa01ec08f960d2ada09ac9fe4057a1be187c20f872900b63b5cbcc85b133d20304ca0843f02ee452c93a82c11dfa43d40519116809319e434286430e4618ec3208dcf01820c6c03a931c807f24a4bab403780021cb200dc305028e277a00ac493149d000639580370002005400d804915fa00fc1b18823159900fe34b8049000200dc00a8aff15fa006ca198b03007e137201bc6970036000402486ef006e2c240ca80570c42150491b8a2928662aa45678b0f090a2334c908a930f9e218c44b837f24020c946df8adf0442176c2d9838b31f6123457887532612191421a405780922c245708701161d00fe28b92870bc500de00d86b5000200dc91b83650f76208c0af8ac8806f006c25a80010f7600dc514882315a22a8456b88b5032a045c2e2992108c212ac16a971510522ad444d889f09322b2c2a2851f10921f64974840907022b54147864d05e221da01bc4b50d6a1a5c55185c530fa2adc0668ac8803700040248b1d162612d401b8ab3003601245898a290ffe2b6a01bc04916262c7425a923700372bb49da92ef105e0692000c697003600543958541246e28a4a198001006e00fc03f8d3d190e183c11397d503621f1a01fc823190631ac314828d0776648201bc621009234746908a0b18e9000651492370e560124000803f17b200dc0fd403f8092299463c8bd5070e33f2000c4b514521cac20f8001032a12acc3e8a6505aa26744cc81170e32144428988290e76226c44f851f0ab61e5c3ec85e70bb265ec1c08289268d000691b80011452015c008803f18e5015e5f58e31192d00fe34b943300061ad40ca8a29246e1504307828d002238ec6338c8d1be62b543138ec1091a1d4c0b38d8720f500de0f2811a803700dc01f8015009201bc00d8cfd1446287c63c822700ae1cac69689ff032a076c4668c2d1b4a0a2414587cf105e4ba41bf85590ab6065c0a08743112e1efc900866880af012465b804919ba02b43958d2c80370a3401f803700de0214024801b0e561c0463e401b807e00dc03780150036021439589ed092e183c0248d0100ae1ad469281cb1862032cc76862703e902160248c530e56089c65c862912ae5a1c04585b30f22) (ReplayFast.packedGroup 6 0x263406640678de21e2c033917505871c948c44067921605940d282e70c3e019a018c325006212c4342874924aa0be4a328ff302ca3f02159d7ef15260a765848195161e64a4305991f0fa1044629e811084a30594457423582ea11040bc420d80aa037c12f820d143259da112c23b05bd084e0d68eac83ff28449e241ed8c16124cca9888d111e20fc39d8e170ab609f40c7887a83af1a1415e8a39005501bea10806e833b011c0208f4a80df0ad41b5835d0be60674a2f9275334611d403794b70e420a5c378808903561e840eb81ff028a066c0b581ed227d07fe37894b7033a02240d5806f052e07fa104c2071f2a131c8984207af163dd20ffc36b33460ad41ae85f30f42075c11a860308ea1c8437891371baa5bd406d88f30a9237ac0f6d60100f201dc59f949b03d9075e34c8250837749d4004970683571b5427e406f80de0dac1ab9879296e1c84358815903563dfcae7988101fe16247b741ab86d60d5cc3c806f296e0564ca9888b101a1bc40ce80890d1a4eeca2f81ab2d7e3dba0d5cb3506ae1a341b586f1187a03fc3d0850f29925a548ab82c321d101be1b5835730f2067423a808128be369459a868f06ae1bf444292ef271e0dac37888e7035603fcb5f8f6f16c601bc57b41ab8a1e46620ced4b706d60ad44e486f1033a328425e84bb027506764e486f1056a328436f802f0e420dacac186b106465a542a6847506ba668c2f986030eba3c8c1df8209167e11ec2358deb1afd05fe12282830406085411281da81b7036c1ae414d8d1e1a2c5d0413586d21bd445b93ee824320fc3cb828d0bce177c202840b27ca4a7c40192b8819f315c0a6868d019e316c53998d0819f315406780c9029a06544cf8c56819f033c0908c52819f315c067988c8243315c62a814d0c1604845cd953311222c943ec8c4f032a66f4c9493ed17de1514064854b2f3104860a68c550a3a182c0d29953164a22144478c4f25de1cec320819525d64e649f691d9091a143406483fd0a96650424385192d920374cd08a3a820f00bc37240cf882e104458a8107019e075c0a641078606313c13c868d126d033e305841708222c540678195110d033e62f80cf1152315207ac027003e04846e040db845e4fa2046cd2f163224bc17e4069a0423adc3268dff03fd00be36a86c900d200bc04680350de614a404c8213006e03463928f40811b1bcc27e402f80d200bc1af8634805f1b543648069066a1bcc15989ef1ab600d404c802f02e60332017c0690daa1b2419a86f3056627bc6ad80350a7a045404c833b0dc21b7c60c80db11ba3c7c27c802f29ce03f421d8f210ae2034410380cd05b60b6409a974f0b1e3c542fd808d29c503366629040806b1b8403480370de60cf419a86d50d9202644ef80cd0e4a152401a95150bad03364af86f3067a0cd44ef84db0676119cab580cd310219041b8822d12ce041c16c82dd037603d407e84351f3d041e1169881082e1bccbce81ab033a09ac9d483eb0bf903d616c817e819b00d4a8a88dc802f1bcc083801681331b2403480990d42104434f9777011614bc20e8417313604542fb8603067a0cd40c786e10dbe0c946f3932b1aa6257c01b991b06e2432c0d0877105b603341bf87d50fa220fc97d8df505fa09bc08d993304e503368a58ea7162a04f4cc6828d050502663798069067a1b5436486e10dbe02640148021004a005c07a829d1bce066c6a9807905de0e9406681bb0b1d0336014833d033601e401080251bce354c17783a526560e5416e80cc85df115c2248b3e819b1e04066429d813203d4034833512be0dd4392853481eb1b543648069067a00a43798021002e009419a89df0a52059499588b102d655a44398f2b034633dc14e8374813301a419e83350732379c458816b02ca03d404c839e81eb03d4177863481330dd41b8872500ca08c404c439f8de601a419e83350daa277c7974399873214da1cdcf6f15ed0e6603486e1067a066c03c8d5311624cac6f3833506761b7c26084bf005602646e684130be608c41d283711de651cc1cac0cd02c635aa1c9d14b14ee47021c5d7ad155500060008a96871300046be4387800235ca1c1c0010ced0de60008dfa86ef00046314373800262621b3c0010bb90d9600090d086c7000480343618002480a1adc001198d0d660008b4086af00049d5435180022e5a1a5c0011a610d260008a2a868700045134341800225e2199c00112e90cbe0008bfc865b0004617431b80022dc2187c00117050c360008b36861700045b5430380023192180c00119b10bfe0008bc085fb000469d42fb8002347a17bc00114950ba60008c7085c700045d242d5800231ea164c00119fd0ade0008be88557000461c42a980022f7a145c0011a6d0a260008c1a84ff0004642427580023412139c001198109be0008ce884b700045bb425580022d92127c0011a2109160008d128473000462442378002351210ac00119e9080e0008b8483fb000466941fb8002353a0fcc00111d907de00088e883eb000464a41e58002337a0eec0011a55076e0008d48839700041b341b180022f320d7c00117ad069e0008ab0834b00042a141978002328a0c0c001199d057e0008b5a82a70004606415180022eda0a6c00118b1052e0008aea828f000454d414380022c420a0c0011609049e0008af88237))) (q (ReplayFast.packedGroup 6 0x3e47c481cd044a431a0e6cdb1037d071e37a9263024a22cc27b84ff0466243c2c281c682770114835843b0176007c17a90ff052e0b4a047c43b008a023c0e6910a811f037405d8023003e023c09d41cd893e10eca2f821a811f0ad49e34065808e0194236917e80cb10ec781804500ca5e0c135910280cb10ecb2f806530ca023c168830501be378a032c98d087500fe5c0843b056600fc21d81cd062e0c24379868332aa19cc2608a3d188e15cc03294c11fb9019620b81e3007201920e6c03f082e073429c403f887647d402282b30622440c022843b23ea0acc1888047221e11b4889847d062a105c37985390ce612fc51e803f188e41ac88a807d0aaa1f6cb7485351ec605cc8868ee5084a26fa169c37b21f50ace49f995485631d1c3b297e50ce1021e04382d2853b125c249819683af0aec0eb4231a07e3fcc0c38f46845321d41e392cf1d12039c25e85031dae000420693c7130108863588371310107b614683b0839f1c948de419f81d250fa0ccc36f0d621bc434d83351042378451e8dda832708b4118801682af07a4b6e831881ff09fc17d8d9304b50216a9784390d060692033c031006d01069ea88310ab60f8c11087750d1a525c4b683d311161274406880514ae1d14b658041031900c60188067010a055c07f81ec82af2c645168af281ff36340ca803127aa20c42ad82210fb203fcc948493151e5fbc55240ff80622abc25a94972fde0662042c067006201bc03f8085163206546c693ed155e1404581408588b200c43059953111a222c4428891107e1edc97787d9010a234446a80ff032606449098157152a61e4c2b984b301a0df20abd6892fde08a457f40ffb25254d454a97ef15550216c2f99bd006206549f680ff2d12140404240ff81fe5fbc55340678062055c30599530abe224456887d9032a4fb400a9929159a2b2c2a296bf00ce0dbc03f4157afea2b5a033c4590062182cca9855f111a2214447889115a222e445a884925de1cec3ec819527da4e1cc2f806724fe12d428f93990ab62b3419583290c9219340ab83fd08125b44b5f854b01ce0bc40cf8ad5039e1672114d479155508864158891239d07b6037807e810b0214c2f4199910a224497787d926c20e6c1c0404fa2ee27ec02740838d76016c19f850701062b7a057d1c7015e016c56f90df0bad0216c3c8d8d1669019e0cc84990ab500c6018800d801a0214033819503da12e42a398970eae5794110854515924fe444887d932522b5a110c221045220c48fa88eb151a47f45474221950e2a8c97091f5154907b600681ed00ce5e640ca9497111e224439d87d9070250c407f41ff9b5e5e6414b9825072507b6033808503da072c0ca85490e4a422c7f69173267245c48ba853d14f907b6006890903da14a42608067055a1a6c0ca86f1292e50dc448998b0fb201841c0882101fd07b60338195010a07b4a1b8acc83db0034bcc8067032a50dc5488a5916050036042806700fe07b40ff819504420034ae69091213e636449f81cb0e3e1a6cc184221923607b4033819503fe02140e5909083ff063c0f6807f00ce07fc8fa84b92bca246ca4b88910fb266f455287df154507fe0c781ed00fe02140339437001b0034566869b054e1ac4581860b000e041c2d9868d2f824c843e885e130be07fcb7480b283db01fc04280670a8e07b40e58725128a0654a638fef02320036566800d154d07b639281ed031e019ca1b818f0a92151c0338aef0fbe032429e8b032672124c8c941ed8e4a1c7434d85470de224c42a4854700fe019c0ca8fc302322bbc3ef80c9005e14f40f68b02810b019c11081950262021414e8aa4810b04c4320854923ea65544f28aa7155e021403f429d82621f7c5519873286e2a9a110c06f00ce363403f406780ce088454a813115560a7457986410a9260948fa99552bce18d449f807f02d600bc1938e8c853b04c4555829d01020dac03f96f916310a760988aab0d1e14f457188df163104c64af835f026108860338a9515a2088432085490cb62c62110c06715a22bcc54a822b30f22c64a2a89af0f3d019e37880670972151c35d9897310a4bcc03f8ad1311a1a8455581cb064e00340c780cd04f6035636a894a80cf2bfc1108ae30a7a104406a807f053a2aac2378066853b51e43da92fb2a662c6206acaff2f320dbc2a4802f16322bcc305829d155654c44458537071e035458b429d963218ac1b7829c84432bfc20f82212f320dbc2a495a5005e01bc58c813d15e618ac8b881cb053b242465488211df612c458b81130392329a110c41f00fe088435894872fde0db42a48aab2b4a00bc193813d22a9088603f8aff00cf477c568403196120884554868f00ce22443ec888f0e7606540188b0f32522a4cbcc8b09032a50c49758afd0926152c5784221961206540188909053a2a4c410979909ea50dc57e4031806201fc55483270d1e019c44887d9270e2c22033d8d1161d00c603f82b3159e1a6c0188b09032a525c34691df111a22144488afd109220fc90d87d9251e0dfc2ed85e1064a2b7c2d98b0f13ce07fc3278af115c212342a596bf1d86103407383af30122c32018c07f05662b3c153869b0de21b9c5848b0f032a29643058a930c86654c346899f110a2244b928afd0fb208841bf83250062250c1588067211e422c0d28725086e) (q (ReplayFast.packedGroup 6 0xfe358836f3102339c6418885243614f458c91752b32072c1508ca9007d018e0228c8324563472023c045190600f46e88d3c808b018c01e8045197e4fe444292ef0d1a011c9098d1c808f1ac40238b7502622f740378c37310600f2023c36d008e521a031c03d289e011601b803d00c63474a4b88910fb22214977888d0f2e01140378c3700ee0db45ba8b1930f21864a248223047e0c9419381ad17ba0abc32540778d6205649c7968b19cd011601e868d292e222c3d68077008a30dc8ba835f17ba0a8c19394fd22b202340d686df20cd01de01b872506da0a5cc3c914a80c700f4237853d2afe5ba40408bdd1a06515c44291e125fe1c9469e403f81ca34d201ec06303ba00f40fa815b007e51f2032c54b045100f601e80370d76019417282b680cb019401b836d00de08e417e819505820c9c392829706ae48ec050911c80cb00dca2f82b705fa018c0ee803d00de5afc11c8215064e4e1c03287d080c700dc17e803d00c647d410a4063807a151c25c80632bca0602031c459032a00f42a384b9083e123c25390b9053e3d7c0588203312e0a0c04c9167064e246c15b404580de00da01fc82b264e011201ec2fd00a207ec03b81db007a0adc0318215048a0ed4355803f047212cc287869525122054037986d03e9018e01e82b7048a01dc0ed86ab0ac6018c0ee803f047201440fd86bd31021524c32995706de07d42588e91040500f6122807703b61aac03181dd007e08e402881fb0d7a0ab448484bf011262042a49865005e0dbc01e81f5032a080c055822b0c6650c441b945110690226122803f0472242428784b1055a1a6c0ed86bd0de208540538e83039216cc19a8107119e0c7a03bc077056e01440fd806303ba00fc11c863b011607d40ca86bd0de200bc044820306de05bc18c8e332f6a2064afb97072bb22b4a045c36b008e52da044c249032a0d5c52e407780a207ec03181dd007e08e431d81950d7a242419a8ca913ca12fc10181f5045601dc10a8133016218e40e481e704ae022c3d1877326520634a00811303023d0cb74853d037101de02881fb007e08e403181dd1952080c19a82ad032a1af437882450a92105c1df8535286220d44198797101a5ba43258181029e06b49e882371dde042c3038eac80cb4b1c9c74063807e08e402881fb048a01bc0fa80558a1e6162028c711006d0116bea810a80870ab435b8cf3066a12c4713831e807f0bcc021803f03e9010e179804303f6091408c804506da014c17e819500a1014ec6c978080a30bcc7e1948d056e0c9c0508fe6808b010c0fd86b1048a0bcc17e8119040601440ed817f03a20654022804303f61bc41798245126224fc34d869932ae0adc11b8dc703b9014602181fb05e6091408c805100a60564392863b05fa1bc402a829706ae3f7a02ac0891d7e6364a63810508d6526a029c2f3048a046402181fb00a21ac43788053187a0acc49892bd1c2a077434d82371b8e0ada029c29706ae3f92028c63b04061ac410a82b90162014478880c31b92008c09940518e4a1534023c1590101011614b83571f7a3f543c581f080870bcc429881705060914a2582fc807f0a0c12282fd289620549009353021500f632082008077580470a926e803f10fc0294005803e001421d803d061200ec6e4826b1d0900f600f800500aa10ec01e8dc91a4e0c447ee403d803e001402a843b04d63c0c7ee403b841e0c2401e401f800a00ec693804520d6001401d92a7018643ec00f80450876442c17a80b48077011488580450876098487d804720d6039c022804720d6098402890fa800b011401d8005007e442c13090fb008601460228e2b08760dec06a90fe80870114002804320d5011e0228043811e440a01fc045000a442c0228005087600fc18290ff1e0641ac1bd90fb01be04ea01fc03b06e1001621d800504d601da002c03b007e10ec07c8309062e5a2c002970700a2172c02181e900c60192021c43b2e0e010c5178959016e269a021c043008a011c07a8ad5130e262c31784b703a503d682583cb02b624ea032c43b000a5c1c07c830900a2172c01d80652cbe072c0ba4065887603e41848064816f056c70840518876001407c831706120684105805101ea02dc0f496950d363f7421d8047028a28f42f78e9b1dda1be207ac43b01f2001402883091fba018e06e8e432bb1014610580df04be0a52002c43b024611b423e80f906120c5c07a811f00c6083450c82f3026a22cc05c8a61000a014489c915b1dea43b411d9177036a43940b183ca826b10ec07c8309041a55c47ee4123808e463a07cc047231e10ec07c95cb298e04ac0128eb31fb903e623b846d285603e40128eb32bf63f744fd917681f311dc236942b08764f1c162812300f607c4032c25f1fb900ee21d803b284202e4117806504d6668c1ae82bd31b200ac1e0893480cb00ec11786450172508421d8045008e443c236806533460d7415e88b331b1019601d804500ca098487d808f20d610ec02280e7826a02d61bd90fe811f011405a403b80ca10ec022808f00ee00ec05ac16b222d01de18880770176008400f841903e6039c0954077862201dc03a81eb004a3b5a01dc43b011e597c032834f0dea0114023910f1dca11f42368265027601dc03a80df016a43ec01d80452052011c887834d0876001487f81c7004a) (ReplayFast.packedGroup 6 0xd7c0424039805600146d7819520f500ae023836d0106011c9798c2512fa067c2a6806f00a60db400e9781005605ac0b984450bae00e423d81d68057011cbc082bd0d0a0db4cd18643045e4bcc612897d0c3e5d6c0cf854d00de014cbf7803d003a3c9420f8d7f00e202e423d88b102c6063c0158a392ffe0e5c2d9805f00ee37d45218067111a221468c8121267d01de17d82ab04ea0224154405f80ee389402f4077807a37d40ae8066808f011c20896e90a7a15240dc856e8097182c0254047800200f4023807704aa0c6c12d814706ae183c4bb4077807a011c000806f32a6221444892ef0fb20014018985f167601dc280807b166501de5b68b6132262d9a023c297000201bc03b825b028e0d5c0ca8047003a44dc0b59072808f103432086f50e4a48ec8a5878b02d205940b595692be6357c0e0804712221404ce383a32b1e22c47eb4077852e0004037803d000a00c4ca988910fb238e459d807b00ee2cca046c54d01070234041808f852e0074a1097ef011d020e04196bf007a026402280ab01360a340598067027a046c09392eb0c56027a04dc083013201142d0808d013601bc0bb94652509026ec4281a481335afc04184a7000200f45a98005226502363c5801d06be668c0df993502d6058cb5f8083094e00f47928001011a190c5a9800522850236ce1806f2d7e129c00086b1007a02341ae9781030a2d4c04286d511590236cd196bf0d6219d434280f10a0e35fc69388b1005a5bacbff4083ad7e00f400e8f250d6201bc041808d2672059cab088ab06ba17c433a86852f3603c4283408d80de00741af808d052e023e05786752f010236cd180830d62023403796bf007a0074792808f2f02011401686750d0a5454507817703c2519466585070b4e5ffa041c06f003a05ac041822f052e023a041c01d334605c40b9816b0d620234037872906be107c01e8f250dea0d7433a8685015202bc302843f088a3b44047802d141e0784041812d01320a34147806703f2046c0ca842e81334a1427e820919c5023e002805ba50a016c6ea408d8c860a5c00287212271022e0d9908a8113371c1a5408596660c345988597165d01ee347980a80bf00f41b1998b265a44da00ed785052e4484002c03d06ae0a3403340018f7a00f4143805f0e4a0004002816b2295001648f805e8003017c3928f2100be1c9403b806f04921ac437a803d28ca0004b2f808902ee05d4269834d1e4a007475e807b09ee380445f8ca11da201647248a53223a05540028593229101eeae3931d034a01d400f807a803b0224042801d2b8e4c740d2807500f73b0c060401da3d213fa000c06f28ca017c391872500ee1ac437a803d011a0d34792834f00f6000404584ff23d2052400e820720f100760c18f3a8003519404784f707d6249c0bb8001094e10c400e400180026554302843f0349023e98e8989048d01ee124803d126204a409586d100fa01ec03a8027004a07ac3ed808b131212b2045c48301150236037946500be1c8c39280770d621bd4ab4863502ea05e404d81a5086e08d4225844706a660640e2808d030a24c2046c6890daa1b4c7c6805907160aa2045c05908ba2eec13796f91825017e02f8dd500be01bc124928500b70224b5f80db018219d403a805a811304a409580751c85017e12486f5007a017c69380dd04da152c32099b911e602ec003816302d617cc011819b00fa23ec89f405f80de408402f816b226d01dea2f869b00de1bd4392804713be3f9479080470336037479d81872069018e2498462808308b4020404f86de055a023c35f038501161b6826280830084ba5403f8a924bca01ec03f032a00f434686fd11221f64023837f064a223c39d855b07020364102827d0082156428885130a1a011401b804f00c605ac0b98171058e48f4263848d007e1c943c18edb215601dc0d296c92b8e394c64d40638d621bc401f87251bc605940b48b21208236b4778806300ee0694b6495c732ae326a03bc41f2dd25b04511935c80c719cc342838d2b0a2ab492a952b2dd235b45ea404f806e011c1618037008e00f401f819533161a3437e88910fb20dfc192888f0e76156c1c080d9040a01042ac85110a261434022816302ce1c9451d90551f5a3bf40278685071a5614a9590f505da04fa027c7250a66288c67e8379309247a46134047808200f401f868d0dfa223c39d81950ab214342ad8045009e00dc01e803f0d1a1bf444887d9032a0e0406c837f040a144428988852436011c5118a1f0e861efc0318c7900de056414191751b1a0d7c5ea4063840a19a4113822b0525011e01f87210d62144c01e868d3102573c64d8a09140a309429e87430ade00c43df8c6f31ae5c3c1984041807a00fc34686fd111e1cec0ca85590a26156c44887d907020dfc10280d90081011601f9439007900fe01e868d008a320c01f8b7500ee011c58c829730f21864430887d229644b444682a1039605c43cb833504260bb2023c063007e2dd4023803d0a92339c14d8b1880ef011401e868d190630dc03b803c80c734740228c83007e2dd41158285007900fe0228c83008e00f4a4b888500c61a3401f8d03312e30dc03bd8d7163100fe0228c83008e00f4a4b888500c6223432186b10dce12cc8ef8c3706de6204673803f197e1b641ff824b1a6a38cca948dab1a5d)))) (q (q (ReplayFast.packedGroup 6 0x5416a8349068603bc0a14023834a129c0ea40098a9a1bc46d08008803f0aac19680150511004e6098b251851004601e8011002601142d980230dba1b7c368805d00da16cc01186dd0dbe1b4402e96bf003e014c02f8049035d017e01186df0da216cc36e805d003e014c00082a50486050c0ad81cb207501760ca96bf0c82646c00f805300021ac4378805d05aa0b8c17489e1019e01a408b805f15aa5d6405e80718c3e031a034c1950a8a0a1c287994880bb0654000805d2d7e1904c8d80010d621bc4033828d00be2b5431381ee80bf0c6413891c7188d0116008801300465afc2d9801f00a600040228b9f04fe1a3ca99888d26ca2b44b26946f15aa172463f4045808a017cbfa8bd080bf182c1529531110a486cacc8066808b0aa417d82752fb61f1c3e48829191e1004090811a804716cc00f8053000219041b78725008a01a4011825b0552017c316828730a20a94306865511863a0413940238c16196c01140698a8a2e7c126827e808b16cc1b78001032a0114036805d8a8a3b847b04045832a014c00f836f0e4a0174022815b0af60654a3e882b25de1dd4993882f03164f7497580ab1cfe054202ec195003e16cc1b787250dba000432086f10a8a0b8c14380570a1e0ba450c8de9019e01741d185d108ca01a4307811680d30a1c31698571d82218c246879d1b79017600085b3017a4ddc08b4057a17a54f48a4404980aa06c2022c389063629740d7402396662db40ad868f280d004e008801f0002072c011854b000e1ac400980452ffe015a022c01300460cdc3928045326a57d4ccf40459e82354c45880688027008c37881ab0046152c00386b10dca1c9402e804503d2077c0099935107a04da009c1031e06359c05295d900f2004c8014045852e0014081800b2bb10096458801d0bf5008e358968b003e00040e5979900e100860108298803f1bc434d83351212007cc0f8e73000e000c27080f729225e64530401f92120cd402980010c821ac437880232d7e152c50c84bb06de1b7400f83111b9e298428180211c82260c2e5876f02c600b200fc0232d7e0dbc48484bd0976152c50c82ad003e17c42068419114e16e410b99e90176034a00fc90900460cd435882ad063e13dc19c86dd2d7e0dbc25d854b0b66014c00086410de2122c2408045091a0fe400f80e12af623ec19080bb0092001432a886524024bec6fa82fb04fe5f5408d4023855a242419a80530d36190435886f100ee5e64011831f188e24a408080750722130c9e9848a80475e64358968b121219041888471004a130cba8802309163c3c240402584220ab419a8025021a0a642e585c924ad01de00382ad12120cd434d82c10d621bc4392952d2bbe378418388190376241c51e810100ea04b417592570b065b5426185c90afa338c274860504ce09740ce8dd5051a0a44147837b00ce046c0fb851105623de2029c05323ea00bc003958532ad01ce3ab8007303d01c614b8005123d01be3789707147a05d2029c4170a921ac436882e10dba00bcbcc86410de215ac4b880530902121c1f793a90b92038c092807511e65ba407e405f8552096ca83827e80a716cc2a49799000212340028655107e218c3e387d5111a1e741c0819500a6096c1a3827e80a721840064011807a0004008805f0a92105c037819512e201b4029406f807a004402f80010a922fdcb748c07005e105c03393f9110a486c4468797044e5e34452970f054206b45c8864b0a69017e008800100be2fdcbfa8c2880bf004401e800100be2fd4036c65f00cd017e9ea87d11c7201fa029c99f17e5004601e8001065e0aac3588011065a152402f8153065e0aac0ca807f2f3e0a3412187d505420d4441f869b1aba27bc2d98053020d017e19780112dd20cb2008c01100fd016e249862b0ffa20fc22f941d31f5015e392831c80a7001c01b404780ae01ca022c5f90c064fa40758480807f096c058826e80533c94014402b8d360864278402980521bc40bc8c03019900a600384eb01a10076771803d0056007401486e10dbe607c01b800106de354c0e58fb730ce025405f401d803a00e60008036803b00bc01b86411aa60dc446e846909f209a401c9a0d0146249c00e403991ba03842db84a3005b069416b402b8dc2140c2368d5311b900a66a986c90daa1b846ca8f20803f0fe4070801f095d00760e5817a8003000414b8001238e0db4995808f003a1a14bc0401d80524bcc2a68001238e01bc094802b007a0db400e8f250d621bd448793e7005a00e407e892b01221054a6182bb015900e635886f514d6385406b402d810e437cc0b80fc8053000401586b10dea00f4014836d25e6621403680e9005e32b403791c701fa04a434c8a6b1c2a035c86f810680530a5c000c02b000201bc014802d000a00e43e18635007e47d4159982502d6014a01fc03d094e2d4c8a24039805a00a40028725008e0202016c02900de00ac358803d06da190c979802d00da00fc4f19785334600bc65680fd018a3854507402980724bcc1b6808d00720db400e803d1e4a4bcc01580450c8600b4117806f0d621bd4b4488d308f603f4a388699141e00a401282bb1c6900e601581a50071014e3928f20808f01bc00e816b00b500e6000802b00de00f400280470072450c24b8a8d02be365c430404784b62cec54a912b00f6) (q (ReplayFast.packedGroup 6 0x477cc468008800b024c01e8001161600141b9868d001212cc9128002801333540644005807a00045858007092e124c64d81970a1e12ccca9868d1d4a222c08e8003802200f40008019000600240018005003200f400880670016197c00698352a6500365e8865d1775002e03380010d621bc4005854504f2190c1b79799019e1534027800d173e1cdc5ce400d95aa189c146860b0d1e54ccbac90f911221f64318819509260e1463083250d3201c2005c28d0002072c12482971259000e0028019007a0044001800b001a182c14680130f62197c3e88865127a25045dd838106fa0a04beb862b092a06447169272802700045cf8b9d032a18ac02484930fbe151487c80cf00aa0532005c003007a000400280190c160044a99888d110a20fc90d800b0b66019cb87801330964a7c2a286270bfd004ea99888524365c3c146888d0f2e4d9400086b1091a2c2cc39853d000e08f4083869918fe50e4636400b8002004c03381cb051a002c8979529052d004ea9988852436223441f93650d1e000430580130b92019c14695d328de5f5c2f08dbf18c1004e000800d001754cc446883f0d1e182c146964d2fae2b5432f8ce4800700f4002801900221ac400180070016004c09c8699020e16cc2e484a500fe574c95c868f10de04245c840138002149444693650f2e004c24680170a7a01fc146801f047a2e2200fd7230cbe2e4200bc98f180d004e00088852436004c446883f253e01fa009c5e10c562fc46df8b8c8017001c000860b0d62002c00981390a4a223441f984b002e09e2009c00b0d32041c2d985c9094a41bc4234003807a0004002801900221ac437884b90a8e00bcaf280032b8e00ec009800b0d1a24dc13c801702721a6470a82cf00d6662200bd3f9110a486c44687f50c164ac400b89971719005e1ce84268027301c39b8c008017124424b8c12800700042a384b92bca129c35886f100061b4c27886dd00d628d44de8ef921825e941b882bf035249ac135800b1c320a3459180b2800b006401e800100221bc4002800700561b8436e801312360022009c00312120ab478e94911042138c46040058d36006401e80110d6200840028013020e16cc00b8c130c561a34ae9807e802f065401e801100320084002801e8027004401e80190042001400080098c16004c0ca804b17e2157c60840058002607c2d98009121212fc35882ad0eae607c19a86f1000a1c94390952d1bc20c1c0d09257021e471c00b8e150afa06dc0de4005b03e24242f687570b661a6c35886f12f3200fc42e9707188e35d412394c1035a019c00281d900b2025a01fc297000a3c82010c69b003200f400886b10de2008419a82ad303e16cc01f8757147a560c18f8725008229bc0b582508083172c0b18982807f0004004c0092f321da43058f610a8a157c5af89e716d9008601e818f0032007e129807e8033007c01e800100220064197827f0606065431584930092151408b9897253e0ba4436850f2cd9006600f803d0022011c00c80210696182401f989700860aa4020807280875c8c08d404186de1bc4654960d1bc100fe137862b04b600fc14388d90f3e1cf4900886f10f20aa4b9b8072804309bc31586b10de21a64029800704ea041c25985b30b920a2c1da86ab11122114425884d1c0e206c39e82a90086396c0e4836f0ad2096a00cc011007a007c02380010d621bc40ca8041094e006434c8053000e00841b7802f1032015c410831d03960a8404582431ecd015e0ca8125147a471c84c8ce30926015a010c6b10d32014c00381070b92552c2e884a7032a1bc4010872500b600bc42e8929024a28f4a60930100ae338a02dc02f14810086358869900a6001c08385c92a96174425381950de200bc02d802100ba54f425481ff000a05ac48f4021818615ac010405d91f2015c32c405b90ba24a40928a3d298223e41c3805880a71a6435884b90a8e1a0200cc011007a007c0238041094e1ac41ad80190a8e625c5338053032e0e0c735825480a7124c02491a902be0e7407d4019832a014c02b84930092143c18580cb01921fdc00c85b32a52093a02bc50f0601014e00384a700a603b40cb830127a2125c40688330ab9014e24981cf1a810106c39800700a6015c02080ed0602049c287972303320bfa020c05300ae3d14017864306de0104c398007032a124c6a0805b0b6663ec43787d91c72143c0a0405b800e000435880732ffe0ddc0e581c5063a5c1c6e9405780a661cc0ca86b100ae124c024830b01f6143c2598609098a15741878835106218ec41f805b240263ec2f38dbf0b6601cc18640498092027202bd873000e06541c383010a1e015c392994880a761cc00386b10d32014c02a81070b660174648825480bb027434c86b1000e0c2c083850f096616cc2e48e83061d015630f869907461ac4378864306de625c719802f079e0b3425f83a080a706543078127092601240a3836f2f32625c65681410a1e3502024c5d90baa176c14380b128aa57f4031404786820ccc14482ab01de01fa022c27f05aa0c0c2a28493050e0274a1a85db10021cf4a2a401f807a0004008801f008a09bc17d827f01fe5f74bcc882b00124c9cbed82a8808b00040ca804503ca0c0c02a985902b60c04286947d10561dd499381892fb6044c17f83351212002402340458002) (ReplayFast.packedGroup 5 0x4c004801717ca129c6d781290a92000c1538195048657340a04017802600140048017000e46441b382a7032a090c84c94c70016050200bc013000a1c940ca81d5217205ac8c140138012004c17d832d05920d8400b8be50252143c003895a802f0bec0088497000e005c8de87252321005e28782c88027002400982e9002215ec13a4013800600440098279054e0044200815b068a323a009c0110026100400b827f02b60b2a00bc60d092e4b5c9db40138c5a092419782ab04560d641204009801a00642538009002e004c008860d003600741b880451cfa3a1c12d857b063500761ff840103c9006e017854722cd006600b96bf001a0dc200bc0130de2004402680190a965afcbcc801f00421a6c0d2801700362f944ef801d22d9006e34d91650dbe0cec00d8025043d005e0088497002e0bea010c0130032152cbcc801f002201340108023092e0d949c082fa80431aec6d78be500424c740d280288047007cb5f854b0de2008c6bc86d52466006c0164023834a4592010cdaf1b460c4c10e401f8a962e0200cc0190a8e002401140198012004c2539167005e008a009c00300220c9c00982a904fe005c48d82fa802f5e5c08d40138022125c193860d032a004cb5582792c0e246c0d34013832a004424b860d2d5609e4b03857b02850046028801103fa09cc0018013019e0a9c01e82430295004e0288011000207f2008c0370d1a0004067800331ae019a005c1191ff1002614e8372800b0014c39848d000a002400880130a52005c00c800b0e4a09da005c48d000a00440098529097e19cc33c803d000e005c083800b02c21a1426086f300c20064004817d2a2a08c200cc03d000e00643398679020e14a400480010e421c9401781cb003e619c14b8dd510ba4a1200bc013002214a401e8007091a001400480010926005c00c87210e4a19e433981cb020e00bc00f82971ede538200fc4bf0cf21a141d581930c3e1364bad845702da0bb200cc52902ce115c74b950d167d005e00980110a521c948ba4013a87e0012008d6e90009003617980028017104422980f308ad00262a496e8800b0014cab848d000a00f42a486412bfe0024342867323ea001c3d386b90002105cca086f3005e041c70a85a70016072c2d080fd09f201bc18f400b8a9219cc35c803d23ea001c083802f1c2a6094342864b01fa66940d18f288013002c33980088017655c0024009800a12342a4803d082e650433c84b9097e001cb708106800b000c01e8005092e124c0cb860b0e06222c40b944b1b1a326c48d905e800b00f41b9800520be000c03d8f66800b0014358803d06e6000458581150006))) (q (ReplayFast.packedGroup 4 0xdf400383250652107c00786e5005214f400682fa801f0bdc30785b30ca21954beb862709ce0a2c2e4834b0d2215d2006c227096a056cbea852702421f1a004c037001a002400182a72f1a019a004c0370006003415380390012003c1548243034d003e00181ed064e046c0ca938706aa1f4c3db9479028261cc0a1400d806e00e40068009001a09fc00182e3064e003c181801505aa14f40e5803504f5003e00682e30d2a000c15183270de2103408b81cb051a38e43e987ad0f6e53f42119479035a02f417490670c3e5afc36f812f22310036001800d0d1a634444887d9173e38e4018400d80f6019a005c88525de22344b6812123b1002601b8007801a005c13f82ab001209d400980050232003c253801b000e1c940054007855609d408c84a70036001c00c8011298e37e40958027025201f41e486cf055609d408c826f003600743929044803b1bc449c81830e4e39446c58f5712621fec26a86890239006e80894c70d9e25fa007c0170556002413a81190026001c3208549082e0acc110991b005e00746d7801b075e09640078fe506f63f3200ec6410a92646c00295ff04c23f8c146811a803736bc98c811b051a3f8426486568033129c00c4017802e0044009804d04f20884024830280334034a6386cf209e42d40c18f5a802f) (q (ReplayFast.packedGroup 3 0x9fc08b8e390c1e0a340ca80370002001c00182f30de21f543e987d7107e205c39d8e1728960c0c174840d2d7e152c032837115aa56e42ad80bd091a187c27c99b2800b000c179800100ce094c0ca868d10c2566c4468885064a20fc9778005002264cc909804d18be088463a400590c2223441f8195031e0a340008005001631d2002c6b10a7a001401497df0ca9003601b8009001a000c15380670236003c0098141032a0014a25850f10261572009c003054e0004033800f0222001a007c0670a42050a006c003054e000434d828d2b32089cb0387c104861f1c90d818f032200cc9b28797107e1f3c358978d27ca) (ReplayFast.packedGroup 0 0x1e800d006e0004004869b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38181 : (runProg 6 (evenMask 217) (s38181,get4 s38181 0) p38181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h46 h47 h64 h77 h78 h86 h96 h106 h112 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38181 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R Z7263 u31 31),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z4601,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5443,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6342,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R Z7435 u31 31),(R u68 Z174 68)⟩,⟨Z1186,(R Z4720 u120 120),Z1186,Z1186⟩,⟨Z2024,(R Z5567 u112 112),Z2024,Z2024⟩,⟨(R u121 Z2942 121),(R Z6582 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4200,Z7586,(R u65 Z428 65)⟩,⟨Z1370,(R Z5159 u86 86),Z1370,Z1370⟩,⟨Z2236,Z5795,Z2236,Z2236⟩,⟨(R (R Z3183 u30 30) u46 46),Z6884,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z706 15),Z4378,(R (R Z7755 u30 30) u46 46),(R u15 Z706 15)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5303 u120 120),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2601,Z6058,Z2601,Z2601⟩,⟨Z3495,Z7080,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7302 u77 77),(R u65 Z29 65)⟩,⟨Z1023,(R Z4634 u120 120),Z1023,Z1023⟩,⟨Z1928,Z5475,Z1928,Z1928⟩,⟨(R u117 Z2787 117),Z6418,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z251,Z3907,(R Z7459 u31 31),Z251⟩,⟨Z1235,(R Z5074 u86 86),Z1235,Z1235⟩,⟨Z2056,Z5657,Z2056,Z2056⟩,⟨(R u121 Z2981 121),(R Z6658 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z535,Z4246,(R (R Z7643 u30 30) u31 31),Z535⟩,⟨Z1392,(R Z5181 u86 86),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5822 u112 112),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 Z3245 128),Z6934,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4414,(R (R Z7794 u31 31) u47 47),(R u65 Z840 65)⟩,⟨Z1744,Z5334,Z1744,Z1744⟩,⟨Z2645,Z6138,Z2645,Z2645⟩,⟨Z3540,(R (R Z7134 u30 30) u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R (R (R Z7359 u30 30) u47 47) u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R (R Z4657 u112 112) u120 120),Z1099,Z1099⟩,⟨Z1965,Z5497,Z1965,Z1965⟩,⟨(R u117 Z2846 117),Z6471,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4143 u86 86),(R Z7484 u46 46),(R Z332 u79 79)⟩,⟨Z1288,(R Z5096 u86 86),Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z5691 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3040 121),(R Z6748 u77 77),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4287 u112 112),(R Z7670 u47 47),(R u4 Z566 4)⟩,⟨Z1447,Z5220,Z1447,Z1447⟩,⟨(R u78 Z2394 78),(R Z5853 u120 120),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨(R Z913 u86 86),(R Z4488 u112 112),(R (R Z7837 u46 46) u47 47),(R Z913 u86 86)⟩,⟨Z1802,Z5371,Z1802,Z1802⟩,⟨Z2689,Z6206,Z2689,Z2689⟩,⟨Z3589,(R Z7192 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,Z7405,(R u4 Z158 4)⟩,⟨Z1163,Z4690,Z1163,Z1163⟩,⟨Z2000,Z5536,Z2000,Z2000⟩,⟨(R u57 Z2920 57),(R (R Z6534 u30 30) u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4170 u86 86),(R (R Z7527 u30 30) u46 46),(R u68 Z367 68)⟩,⟨Z1330,(R Z5130 u86 86),Z1330,Z1330⟩,⟨Z2216,Z5731,Z2216,Z2216⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6812,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4322,(R Z7708 u46 46),(R u78 Z689 78)⟩,⟨Z1533,(R Z5261 u112 112),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5989 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7028 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z950,Z4522,Z950,Z950⟩,⟨(R u4 Z1834 4),(R Z5402 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z6278 u46 46) u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3639,Z7231,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z7272,(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4607 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5448,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),(R Z6361 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3875,Z7442,(R u1 Z181 1)⟩,⟨(R u32 Z1193 32),(R Z5058 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2028,(R Z5573 u120 120),Z2028,Z2028⟩,⟨Z2946,Z6602,Z2946,Z2946⟩⟩,⟨⟨(R u42 Z456 42),Z4220,(R (R Z7601 u31 31) u46 46),(R u42 Z456 42)⟩,⟨Z1375,(R (R Z5165 u86 86) u112 112),Z1375,Z1375⟩,⟨Z2240,Z5802,Z2240,Z2240⟩,⟨(R u128 Z3199 128),(R Z6908 u31 31),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4388,(R (R (R Z7763 u30 30) u46 46) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u65 Z1689 65),Z5313,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6074,Z2607,Z2607⟩,⟨Z3501,(R Z7104 u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R (R Z7329 u47 47) u77 77),(R u65 Z33 65)⟩,⟨(R u53 Z1033 53),Z4642,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1946 u46 46),(R Z5481 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2808 53),(R Z6434 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4122 u86 86),(R Z7464 u46 46),(R Z277 u86 86)⟩,⟨(R u57 Z1253 57),(R Z5080 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2079 u120 120),(R Z5673 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3012 57),(R Z6678 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4256,(R Z7647 u30 30),(R Z544 u79 79)⟩,⟨(R u32 Z1399 32),(R (R Z5188 u86 86) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2322,Z5831,Z2322,Z2322⟩,⟨Z3263,(R Z6942 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z851 65),Z4420,(R Z7805 u47 47),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),Z5352,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,(R Z6154 u46 46),Z2658,Z2658⟩,⟨Z3563,(R (R Z7142 u31 31) u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R (R (R Z7366 u31 31) u46 46) u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z4666 u112 112),Z1129,Z1129⟩,⟨Z1969,(R Z5504 u120 120),Z1969,Z1969⟩,⟨Z2869,Z6486,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z339 4),(R Z4154 u86 86),Z7501,(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),(R Z5103 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u42 Z2152 42),Z5697,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6762,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4293,(R Z7679 u47 47),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),Z5227,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2441,(R Z5864 u120 120),Z2441,Z2441⟩,⟨Z3357,(R (R Z6998 u30 30) u47 47),Z3357,Z3357⟩⟩,⟨⟨Z917,Z4496,Z917,Z917⟩,⟨Z1813,Z5385,Z1813,Z1813⟩,⟨(R u124 Z2694 124),(R Z6224 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3595,Z7197,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,Z7417,(R u68 Z162 68)⟩,⟨Z1169,(R Z4696 u120 120),Z1169,Z1169⟩,⟨Z2007,Z5551,Z2007,Z2007⟩,⟨(R u57 Z2927 57),(R Z6545 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4181 u86 86),(R Z7534 u31 31),(R u68 Z377 68)⟩,⟨Z1336,(R (R Z5134 u86 86) u120 120),Z1336,Z1336⟩,⟨Z2221,(R Z5736 u112 112),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6821,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4349,(R Z7723 u46 46),(R u78 Z693 78)⟩,⟨Z1590,(R Z5281 u120 120),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6002,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z7038,Z3422,Z3422⟩⟩,⟨⟨Z961,Z4532,Z961,Z961⟩,⟨(R u68 Z1848 68),(R Z5413 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z6302,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,Z7242,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7280 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z4618,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z5456,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z6374,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R (R Z7450 u30 30) u47 47),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R Z5064 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,Z5579,Z2033,Z2033⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6618 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4230,(R Z7619 u46 46),(R Z490 u106 106)⟩,⟨Z1384,(R Z5170 u86 86),Z1384,Z1384⟩,⟨(R u42 Z2253 42),Z5809,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3211,(R Z6914 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4396 u112 112),(R Z7782 u31 31),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1700 65),(R Z5320 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6090 u47 47),Z2611,Z2611⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R Z7338 u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4648,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,Z5487,Z1952,Z1952⟩,⟨(R u53 Z2818 53),(R Z6454 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4130 u86 86),(R Z7471 u47 47),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),(R Z5086 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6725,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4267,(R Z7652 u31 31),(R u4 Z551 4)⟩,⟨(R Z1418 u60 60),Z5200,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2342,(R Z5841 u112 112),Z2342,Z2342⟩,⟨Z3319,(R Z6955 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z879,Z4479,Z7818,Z879⟩,⟨Z1773,Z5357,Z1773,Z1773⟩,⟨Z2665,Z6174,Z2665,Z2665⟩,⟨Z3569,(R (R Z7179 u31 31) u77 77),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3794,(R (R Z7384 u46 46) u77 77),(R u4 Z145 4)⟩,⟨(R Z1151 u31 31),(R Z4672 u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1973,Z5523,Z1973,Z1973⟩,⟨(R Z2881 u64 64),Z6502,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4161 u86 86) u112 112),Z7506,(R u4 Z346 4)⟩,⟨Z1317,(R (R Z5108 u86 86) u112 112),Z1317,Z1317⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z5704 u120 120),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6781,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4306,(R (R Z7694 u30 30) u47 47),(R u68 Z589 68)⟩,⟨Z1478,Z5234,Z1478,Z1478⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z5914 u30 30),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3375,(R (R Z7006 u31 31) u47 47),Z3375,Z3375⟩⟩,⟨⟨Z935,Z4506,Z935,Z935⟩,⟨Z1817,(R Z5390 u112 112),Z1817,Z1817⟩,⟨(R u124 Z2707 124),(R Z6242 u77 77),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3615,(R Z7206 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R Z7424 u30 30),(R u68 Z166 68)⟩,⟨Z1176,Z4705,Z1176,Z1176⟩,⟨Z2012,Z5557,Z2012,Z2012⟩,⟨(R u121 Z2932 121),(R (R Z6553 u30 30) u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R Z4185 u86 86),(R Z7553 u46 46),Z387⟩,⟨Z1340,(R Z5140 u86 86),Z1340,Z1340⟩,⟨Z2225,(R Z5743 u120 120),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6845 u30 30) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4355 u120 120),(R (R Z7735 u30 30) u31 31),(R u78 Z697 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5290,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2560,(R Z6018 u47 47),Z2560,Z2560⟩,⟨Z3462,(R Z7056 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z968,Z4546,Z968,Z968⟩,⟨(R u68 Z1857 68),Z5420,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R Z6314 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3672,(R Z7251 u30 30),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7295 u77 77),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4628,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5460 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z6394,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3883,(R Z7455 u31 31),(R Z225 u77 77)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5069 u86 86) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2050,Z5586,Z2050,Z2050⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6638 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4237 u120 120),(R Z7633 u30 30),(R u15 Z512 15)⟩,⟨Z1388,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1388,Z1388⟩,⟨(R u124 Z2278 124),(R Z5817 u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z6926 u77 77),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4405 u120 120),(R (R Z7787 u31 31) u46 46),(R u32 Z778 32)⟩,⟨(R u42 Z1720 42),Z5326,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2634,Z6126,Z2634,Z2634⟩,⟨Z3533,(R Z7124 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R (R Z7350 u47 47) u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,(R Z4653 u112 112),Z1082,Z1082⟩,⟨Z1961,(R Z5492 u112 112),Z1961,Z1961⟩,⟨(R u53 Z2822 53),Z6462,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,(R Z4135 u86 86),(R Z7476 u47 47),Z323⟩,⟨(R u121 Z1277 121),(R Z5091 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z5686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),(R Z6738 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4278,(R (R Z7657 u31 31) u47 47),(R u4 Z560 4)⟩,⟨(R u124 Z1430 124),Z5207,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2347 u77 77),(R Z5846 u112 112),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3335,Z6976,Z3335,Z3335⟩⟩,⟨⟨Z888,Z4484,(R (R Z7827 u46 46) u47 47),Z888⟩,⟨Z1788,Z5362,Z1788,Z1788⟩,⟨Z2672,(R Z6193 u30 30),Z2672,Z2672⟩,⟨Z3581,(R (R Z7185 u47 47) u77 77),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R (R Z7395 u47 47) u77 77),(R u4 Z154 4)⟩,⟨Z1157,(R Z4678 u120 120),Z1157,Z1157⟩,⟨Z1977,Z5530,Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R Z6518 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4166 u86 86),Z7515,(R u4 Z353 4)⟩,⟨Z1325,(R Z5113 u86 86),Z1325,Z1325⟩,⟨(R Z2210 u47 47),Z5723,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3093 124),Z6787,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u15 Z614 15),Z4311,(R (R Z7701 u31 31) u46 46),(R u15 Z614 15)⟩,⟨(R Z1497 u77 77),(R Z5254 u120 120),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5970,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R Z7019 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z942,Z4511,Z942,Z942⟩,⟨(R u4 Z1827 4),Z5396,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z6254 u30 30) u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3619,(R Z7224 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,Z7429,(R u68 Z170 68)⟩,⟨Z1180,(R Z4716 u120 120),Z1180,Z1180⟩,⟨Z2018,(R Z5562 u120 120),Z2018,Z2018⟩,⟨(R u121 Z2937 121),(R Z6562 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4190,(R Z7568 u30 30),(R u65 Z415 65)⟩,⟨Z1351,(R Z5146 u86 86),Z1351,Z1351⟩,⟨Z2232,Z5752,Z2232,Z2232⟩,⟨(R (R Z3179 u46 46) u64 64),Z6861,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z4363,(R (R Z7739 u30 30) u31 31),(R u78 (R Z701 u77 77) 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5297 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2585,Z6042,Z2585,Z2585⟩,⟨Z3488,(R Z7073 u31 31),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z976 4),Z4590,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5425,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z6326,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3680,(R Z7259 u31 31),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,Z7267,(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z4604,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1883 53),Z5445,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),Z6350,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z175,Z3868,Z7438,Z175⟩,⟨(R u32 Z1187 32),Z4730,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2025,(R (R Z5568 u112 112) u120 120),Z2025,Z2025⟩,⟨(R u121 Z2943 121),(R (R Z6590 u31 31) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4206,(R (R Z7594 u30 30) u47 47),(R Z436 u77 77)⟩,⟨Z1372,(R (R Z5161 u86 86) u120 120),Z1372,Z1372⟩,⟨Z2237,(R (R Z5798 u112 112) u120 120),Z2237,Z2237⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6885 u77 77),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4380,(R (R Z7756 u30 30) u47 47),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5305,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2602,(R Z6061 u30 30),Z2602,Z2602⟩,⟨Z3496,Z7083,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R (R Z7303 u46 46) u77 77),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z4635 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R (R Z2805 u86 86) u120 120),Z6422,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R Z253 u14 14),Z3954,Z7461,(R Z253 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5076 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2057,Z5661,Z2057,Z2057⟩,⟨Z2999,Z6666,Z2999,Z2999⟩⟩,⟨⟨(R Z540 u79 79),Z4248,(R Z7644 u30 30),(R Z540 u79 79)⟩,⟨Z1393,(R Z5182 u86 86),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5824 u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 Z3246 128),(R Z6937 u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4416,Z7801,(R u65 Z843 65)⟩,⟨Z1750,(R Z5336 u120 120),Z1750,Z1750⟩,⟨Z2647,Z6145,Z2647,Z2647⟩,⟨Z3542,(R Z7135 u30 30),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R (R Z7363 u31 31) u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z4658 u112 112) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1966,Z5498,Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z6474,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4144 u86 86),(R Z7486 u47 47),(R Z333 u79 79)⟩,⟨Z1302,(R (R Z5098 u86 86) u120 120),Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R Z5692 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3041 121),Z6749,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4288 u112 112),(R Z7674 u46 46),(R u68 Z574 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5223,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5856,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3352,(R (R Z6992 u30 30) u31 31),Z3352,Z3352⟩⟩,⟨⟨Z914,Z4490,(R (R Z7843 u46 46) u47 47),Z914⟩,⟨Z1803,Z5372,Z1803,Z1803⟩,⟨(R Z2690 u60 60),Z6213,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3591,(R Z7193 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3826,(R Z7407 u46 46),(R u68 Z159 68)⟩,⟨Z1164,Z4692,Z1164,Z1164⟩,⟨(R Z2001 u47 47),(R Z5538 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2921 57),(R Z6537 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4174 u86 86) u120 120),(R (R Z7528 u30 30) u47 47),(R u68 Z371 68)⟩,⟨Z1331,(R (R Z5131 u86 86) u112 112),Z1331,Z1331⟩,⟨Z2217,(R Z5732 u112 112),Z2217,Z2217⟩,⟨(R u124 Z3098 124),(R Z6814 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4328,(R Z7715 u47 47),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),(R Z5264 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5990 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R Z7031 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z954,(R Z4526 u112 112),Z954,Z954⟩,⟨(R u4 Z1836 4),Z5407,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R (R Z6282 u47 47) u77 77),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3641,Z7232,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z7275 u47 47),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z4608 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R Z5450 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R Z6362 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3876,(R (R Z7444 u30 30) u31 31),(R u1 Z182 1)⟩,⟨(R u32 Z1196 32),(R Z5059 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2029,Z5575,Z2029,Z2029⟩,⟨(R u57 Z2951 57),Z6606,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4224,(R (R Z7602 u31 31) u47 47),(R Z461 u14 14)⟩,⟨Z1377,(R Z5166 u86 86),Z1377,Z1377⟩,⟨Z2241,(R Z5803 u120 120),Z2241,Z2241⟩,⟨(R u128 Z3200 128),Z6909,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4391,(R (R Z7766 u30 30) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u65 Z1692 65),Z5315,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6077,Z2608,Z2608⟩,⟨Z3503,Z7107,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7333 u30 30) u77 77),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z4643,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),Z5482,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),(R Z6440 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z281,(R Z4124 u86 86),(R Z7465 u47 47),Z281⟩,⟨(R u57 Z1254 57),(R (R Z5081 u86 86) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5674,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z6682,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4258,(R (R Z7648 u30 30) u46 46),(R Z545 u79 79)⟩,⟨(R u32 Z1400 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2323,(R Z5833 u120 120),Z2323,Z2323⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6943 u47 47),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z859,Z4470,Z7806,Z859⟩,⟨(R Z1763 u106 106),Z5354,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,(R Z6158 u47 47),Z2660,Z2660⟩,⟨Z3564,(R Z7159 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3791,(R (R (R Z7367 u31 31) u47 47) u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R Z4667 u112 112),Z1130,Z1130⟩,⟨Z1970,(R Z5505 u120 120),Z1970,Z1970⟩,⟨Z2875,(R Z6493 u30 30),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z340 4),(R Z4156 u86 86),(R Z7502 u30 30),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),(R Z5104 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u42 Z2156 42),(R Z5698 u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3086 124),(R (R Z6776 u47 47) u77 77),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4294,(R (R Z7682 u46 46) u47 47),(R u68 Z583 68)⟩,⟨(R Z1473 u31 31),(R Z5228 u112 112),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2444,(R Z5865 u120 120),Z2444,Z2444⟩,⟨Z3359,(R Z7002 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z924,(R Z4498 u120 120),Z924,Z924⟩,⟨Z1814,(R Z5386 u120 120),Z1814,Z1814⟩,⟨(R u124 Z2700 124),Z6226,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3596,(R Z7198 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R Z7420 u47 47),(R u68 Z163 68)⟩,⟨Z1172,Z4701,Z1172,Z1172⟩,⟨Z2008,(R Z5552 u112 112),Z2008,Z2008⟩,⟨(R u57 Z2928 57),(R Z6546 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4182 u86 86),(R (R Z7535 u31 31) u46 46),(R u68 Z378 68)⟩,⟨Z1337,(R Z5136 u86 86),Z1337,Z1337⟩,⟨Z2222,(R Z5737 u112 112),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6823,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4350,(R Z7724 u47 47),(R u78 Z694 78)⟩,⟨Z1592,Z5283,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6006,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,Z7042,Z3424,Z3424⟩⟩,⟨⟨Z964,Z4536,Z964,Z964⟩,⟨(R u68 Z1851 68),(R Z5414 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6306,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3649,(R Z7245 u47 47),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7284 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4622 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5457 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6377,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R Z7451 u30 30),(R u65 Z208 65)⟩,⟨Z1205,(R Z5065 u86 86),Z1205,Z1205⟩,⟨Z2038,Z5580,Z2038,Z2038⟩,⟨(R u57 Z2955 57),Z6622,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4233,(R Z7620 u47 47),Z493⟩,⟨Z1385,(R Z5171 u86 86),Z1385,Z1385⟩,⟨(R u42 Z2255 42),(R Z5812 u120 120),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6920 u77 77),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4398,(R (R Z7783 u31 31) u46 46),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1703 65),Z5321,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6094,Z2613,Z2613⟩,⟨Z3528,(R Z7114 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,(R (R Z7339 u46 46) u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4650 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z5488 u112 112),Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6455 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,(R Z4132 u86 86),Z7472,Z304⟩,⟨(R u121 Z1271 121),(R Z5087 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5680 u112 112),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6727 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4268,(R Z7654 u31 31),(R u4 Z554 4)⟩,⟨Z1423,(R Z5201 u112 112),Z1423,Z1423⟩,⟨(R Z2344 u77 77),(R Z5842 u112 112),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨Z882,Z4480,(R Z7819 u46 46),Z882⟩,⟨Z1779,Z5358,Z1779,Z1779⟩,⟨Z2666,Z6178,Z2666,Z2666⟩,⟨Z3570,(R Z7180 u77 77),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3797,(R (R Z7385 u47 47) u77 77),(R u4 Z149 4)⟩,⟨(R Z1153 u31 31),Z4673,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1974,Z5524,Z1974,Z1974⟩,⟨(R Z2883 u64 64),Z6506,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4162 u86 86) u112 112),(R Z7508 u46 46),(R u4 Z347 4)⟩,⟨Z1319,(R Z5109 u86 86),Z1319,Z1319⟩,⟨Z2189,Z5707,Z2189,Z2189⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6782,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4308,(R Z7695 u30 30),(R u68 Z590 68)⟩,⟨Z1484,Z5247,Z1484,Z1484⟩,⟨(R (R Z2452 u79 79) u112 112),Z5954,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3376,(R Z7007 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z938,Z4508,Z938,Z938⟩,⟨Z1818,Z5391,Z1818,Z1818⟩,⟨(R Z2715 u120 120),(R Z6246 u77 77),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3616,(R Z7212 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R Z7425 u31 31),(R u68 Z167 68)⟩,⟨Z1177,Z4706,Z1177,Z1177⟩,⟨Z2013,Z5558,Z2013,Z2013⟩,⟨(R u121 Z2933 121),(R (R Z6554 u30 30) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4186 u86 86),(R Z7557 u46 46),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5141 u86 86) u112 112),Z1341,Z1341⟩,⟨Z2226,Z5745,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6850 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4356 u120 120),(R (R Z7736 u30 30) u31 31),(R u78 Z698 78)⟩,⟨(R Z1601 u96 96),Z5291,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2576,Z6022,Z2576,Z2576⟩,⟨Z3465,(R (R Z7065 u47 47) u77 77),Z3465,Z3465⟩⟩,⟨⟨Z969,Z4548,Z969,Z969⟩,⟨(R u68 Z1859 68),Z5422,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z6316 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3674,(R (R Z7253 u30 30) u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R Z7298 u31 31) u77 77),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4629,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z5462,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),Z6402,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z3884,(R Z7456 u31 31),Z228⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5071 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2052,Z5654,Z2052,Z2052⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6644 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z517,(R Z4238 u120 120),(R Z7634 u31 31),Z517⟩,⟨Z1389,(R (R Z5176 u86 86) u112 112),Z1389,Z1389⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5818 u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z6928 u46 46) u77 77),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4406 u120 120),(R (R Z7788 u31 31) u47 47),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u42 Z1726 42),Z5328,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2635,(R Z6129 u30 30),Z2635,Z2635⟩,⟨Z3534,(R (R Z7128 u30 30) u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R (R (R Z7353 u30 30) u31 31) u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z4654 u112 112),Z1088,Z1088⟩,⟨Z1962,(R Z5493 u112 112),Z1962,Z1962⟩,⟨(R u117 Z2843 117),Z6466,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4136 u86 86),Z7477,(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5093 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R Z5687 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z6739 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4283,(R Z7658 u31 31),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),(R Z5215 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2382,(R (R Z5848 u112 112) u120 120),Z2382,Z2382⟩,⟨Z3337,(R Z6979 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z899,(R Z4485 u112 112),(R Z7833 u46 46),Z899⟩,⟨Z1789,(R Z5366 u112 112),Z1789,Z1789⟩,⟨Z2673,(R Z6194 u30 30),Z2673,Z2673⟩,⟨Z3583,Z7189,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3803,Z7399,(R u4 Z155 4)⟩,⟨Z1158,(R Z4679 u120 120),Z1158,Z1158⟩,⟨Z1981,Z5531,Z1981,Z1981⟩,⟨(R u57 Z2916 57),(R Z6522 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4167 u86 86),Z7520,(R u68 Z361 68)⟩,⟨Z1326,(R Z5114 u86 86),Z1326,Z1326⟩,⟨(R Z2212 u47 47),(R Z5725 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3094 124),(R Z6790 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u15 Z615 15),Z4312,(R (R Z7702 u31 31) u47 47),(R u15 Z615 15)⟩,⟨(R Z1498 u77 77),Z5256,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5974,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨Z944,Z4512,Z944,Z944⟩,⟨(R u4 Z1828 4),(R Z5398 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z6262 u77 77),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,Z7227,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R Z7430 u46 46),(R u68 Z171 68)⟩,⟨Z1181,(R Z4717 u120 120),Z1181,Z1181⟩,⟨Z2021,Z5564,Z2021,Z2021⟩,⟨(R u121 Z2938 121),(R Z6570 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4192,(R Z7575 u47 47),(R u65 Z421 65)⟩,⟨(R Z1364 u31 31),(R Z5147 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2233,(R Z5789 u112 112),Z2233,Z2233⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6865 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z4366,(R (R Z7744 u30 30) u46 46),(R u78 (R Z702 u77 77) 78)⟩,⟨(R u32 Z1623 32),(R Z5299 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2598,Z6046,Z2598,Z2598⟩,⟨Z3489,Z7076,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z978 4),(R Z4594 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5427 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z6330,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3683,(R Z7260 u31 31),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R Z7268 u46 46),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),(R Z4605 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z5446,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z6354,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,Z7439,(R u1 Z176 1)⟩,⟨(R u32 Z1190 32),Z4732,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2026,(R Z5570 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2944 121),(R (R Z6592 u31 31) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,Z4210,(R Z7595 u30 30),Z440⟩,⟨Z1373,(R Z5163 u86 86),Z1373,Z1373⟩,⟨Z2238,(R Z5800 u112 112),Z2238,Z2238⟩,⟨(R u128 Z3196 128),Z6886,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4386,(R (R Z7759 u30 30) u46 46),(R u15 Z710 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5308 u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2604,(R Z6062 u30 30),Z2604,Z2604⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R (R Z7304 u47 47) u77 77),(R u65 Z31 65)⟩,⟨(R u53 Z1030 53),(R Z4636 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R Z5477 u120 120),Z1937,Z1937⟩,⟨Z2806,Z6425,Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),Z3966,Z7462,(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5077 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,Z5662,Z2060,Z2060⟩,⟨(R u57 Z3010 57),(R Z6673 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4250,(R Z7645 u30 30),(R Z541 u79 79)⟩,⟨Z1394,(R (R Z5183 u86 86) u120 120),Z1394,Z1394⟩,⟨(R Z2320 u46 46),Z5827,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3247 128),Z6938,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4418,Z7803,(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),Z5338,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,Z6146,Z2648,Z2648⟩,⟨Z3543,(R Z7139 u31 31),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R (R Z7364 u31 31) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),(R (R Z4659 u112 112) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1967,(R Z5499 u120 120),Z1967,Z1967⟩,⟨(R u117 Z2848 117),(R Z6478 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z334,(R Z4146 u86 86),Z7490,Z334⟩,⟨Z1303,(R Z5100 u86 86),Z1303,Z1303⟩,⟨(R u42 Z2140 42),(R Z5694 u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6758,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4290,(R Z7675 u47 47),(R u68 Z577 68)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5224,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2438,(R Z5858 u120 120),Z2438,Z2438⟩,⟨Z3353,(R Z6995 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R Z915 u86 86),Z4491,(R (R Z7849 u46 46) u47 47),(R Z915 u86 86)⟩,⟨Z1805,(R Z5383 u112 112),Z1805,Z1805⟩,⟨(R Z2691 u60 60),(R Z6218 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3593,Z7194,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,Z7412,(R u68 Z160 68)⟩,⟨Z1165,(R Z4693 u120 120),Z1165,Z1165⟩,⟨(R Z2003 u47 47),Z5540,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2922 57),(R Z6538 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4175 u86 86) u120 120),(R Z7529 u30 30),(R u68 Z372 68)⟩,⟨Z1334,(R Z5132 u86 86),Z1334,Z1334⟩,⟨Z2219,(R Z5733 u112 112),Z2219,Z2219⟩,⟨(R u124 Z3102 124),(R Z6815 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4342 u112 112),(R Z7719 u46 46),(R u78 Z691 78)⟩,⟨(R u78 Z1545 78),Z5266,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5994 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R Z7034 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z956,(R Z4528 u112 112),Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z5408 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6294,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3642,(R Z7235 u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7278,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4614,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5452,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R Z6366 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R Z7447 u30 30),(R u1 Z186 1)⟩,⟨(R u32 Z1197 32),(R Z5061 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6610,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4226 u112 112),(R Z7609 u47 47),(R u78 Z472 78)⟩,⟨Z1378,(R Z5167 u86 86),Z1378,Z1378⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨Z3203,Z6911,Z3203,Z3203⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4392,(R (R Z7772 u31 31) u46 46),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u65 Z1694 65),Z5316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,Z6078,Z2609,Z2609⟩,⟨Z3505,(R Z7108 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7334 u31 31) u77 77),Z35⟩,⟨(R u117 Z1062 117),Z4646,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1950 u46 46),(R Z5484 u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2810 53),Z6442,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4126 u86 86),Z7466,(R u15 Z289 15)⟩,⟨(R u121 Z1265 121),(R Z5082 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5676 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3014 57),(R (R Z6690 u46 46) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,Z4260,(R (R Z7649 u30 30) u47 47),Z546⟩,⟨(R u32 Z1405 32),(R Z5192 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2326,(R Z5834 u120 120),Z2326,Z2326⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z6947,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨Z864,Z4472,Z7810,Z864⟩,⟨(R Z1764 u106 106),Z5355,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,Z6162,Z2661,Z2661⟩,⟨Z3566,(R (R Z7167 u46 46) u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3792,(R (R Z7368 u31 31) u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z4668 u112 112),Z1132,Z1132⟩,⟨Z1971,Z5508,Z1971,Z1971⟩,⟨Z2878,(R Z6494 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),(R Z4158 u86 86),(R Z7503 u31 31),(R u4 Z341 4)⟩,⟨Z1315,(R Z5106 u86 86),Z1315,Z1315⟩,⟨(R (R u42 Z2157 42) u46 46),Z5701,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u124 Z3087 124),Z6779,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4298 u120 120),(R (R Z7688 u30 30) u31 31),(R u68 Z586 68)⟩,⟨Z1474,(R Z5231 u120 120),Z1474,Z1474⟩,⟨(R (R Z2449 u79 79) u112 112),Z5868,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3372,(R Z7003 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z930,(R Z4499 u120 120),Z930,Z930⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨(R u124 Z2701 124),(R Z6234 u77 77),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3613,(R Z7199 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3831,Z7421,(R u68 Z164 68)⟩,⟨Z1174,Z4702,Z1174,Z1174⟩,⟨Z2010,Z5553,Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z6549 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4183 u86 86),(R (R Z7536 u31 31) u47 47),(R u68 Z379 68)⟩,⟨Z1338,(R Z5137 u86 86),Z1338,Z1338⟩,⟨Z2223,Z5741,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6833,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4353 u120 120),(R (R Z7727 u46 46) u47 47),(R u78 Z695 78)⟩,⟨Z1594,(R Z5285 u112 112),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6010,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7048,Z3427,Z3427⟩⟩,⟨⟨Z966,(R Z4538 u120 120),Z966,Z966⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z6309 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3651,Z7246,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R Z7287 u46 46) u47 47),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z4624 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z5458,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z6378,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R Z7453 u31 31),(R u65 Z213 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5066 u86 86) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2040,(R Z5582 u120 120),Z2040,Z2040⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6630,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4234,(R Z7624 u47 47),(R u15 Z500 15)⟩,⟨Z1386,(R (R Z5172 u86 86) u112 112),Z1386,Z1386⟩,⟨(R Z2267 u60 60),(R Z5813 u120 120),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z6923 u31 31) u77 77),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4402,(R (R Z7784 u31 31) u47 47),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1706,Z5322,Z1706,Z1706⟩,⟨Z2622,Z6110,Z2622,Z2622⟩,⟨Z3530,(R Z7119 u31 31),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3761,(R (R Z7340 u47 47) u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4651 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,(R Z5489 u112 112),Z1957,Z1957⟩,⟨(R u53 Z2820 53),(R Z6456 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z311,(R Z4133 u86 86),Z7474,Z311⟩,⟨(R u121 Z1274 121),(R Z5088 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5681,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6733,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4270,(R Z7655 u31 31),(R u4 Z555 4)⟩,⟨(R u124 Z1424 124),(R Z5204 u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2345 u77 77),(R (R Z5843 u112 112) u120 120),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3325,(R Z6972 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z885,Z4481,(R Z7820 u47 47),Z885⟩,⟨Z1782,(R Z5359 u120 120),Z1782,Z1782⟩,⟨Z2667,Z6182,Z2667,Z2667⟩,⟨Z3574,(R Z7182 u77 77),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,(R (R (R Z7392 u46 46) u47 47) u77 77),(R u4 Z152 4)⟩,⟨(R Z1154 u31 31),Z4674,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1975,(R Z5525 u112 112),Z1975,Z1975⟩,⟨(R Z2884 u64 64),Z6509,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4163 u86 86) u112 112),Z7510,(R u4 Z351 4)⟩,⟨Z1320,(R Z5110 u86 86),Z1320,Z1320⟩,⟨Z2191,(R Z5718 u112 112),Z2191,Z2191⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6784 u31 31),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4309,(R Z7699 u31 31),(R u68 Z592 68)⟩,⟨Z1495,Z5249,Z1495,Z1495⟩,⟨Z2472,Z5958,Z2472,Z2472⟩,⟨Z3378,(R Z7012 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z940,Z4509,Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z5393 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R Z6250 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3617,Z7215,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,Z7426,(R u68 Z168 68)⟩,⟨Z1178,Z4708,Z1178,Z1178⟩,⟨Z2014,(R Z5559 u112 112),Z2014,Z2014⟩,⟨(R u121 Z2934 121),(R (R Z6557 u30 30) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4187 u86 86),(R (R Z7561 u46 46) u47 47),(R u1 Z392 1)⟩,⟨Z1344,(R Z5142 u86 86),Z1344,Z1344⟩,⟨Z2228,(R Z5748 u120 120),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6853 u31 31) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4361,(R (R (R Z7737 u30 30) u31 31) u46 46),(R u78 (R Z699 u77 77) 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5294 u112 112) u120 120),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2581,Z6034,Z2581,Z2581⟩,⟨Z3467,Z7070,Z3467,Z3467⟩⟩,⟨⟨Z970,Z4550,Z970,Z970⟩,⟨(R u68 Z1860 68),Z5423,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3675,(R (R Z7254 u30 30) u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R Z7299 u77 77),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4632,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),Z5463,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R Z6409 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3885,(R (R Z7457 u31 31) u46 46),(R Z249 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5072 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2053,Z5655,Z2053,Z2053⟩,⟨(R u121 Z2977 121),Z6646,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z523,(R Z4239 u120 120),(R Z7640 u47 47),Z523⟩,⟨Z1390,(R (R Z5177 u86 86) u112 112),Z1390,Z1390⟩,⟨Z2295,(R (R Z5819 u112 112) u120 120),Z2295,Z2295⟩,⟨(R u128 Z3243 128),(R (R Z6929 u47 47) u77 77),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4407 u120 120),(R (R (R Z7791 u31 31) u46 46) u47 47),(R u1 Z814 1)⟩,⟨(R u42 Z1729 42),Z5329,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2636,(R Z6130 u30 30),Z2636,Z2636⟩,⟨Z3536,(R Z7131 u30 30),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R (R Z7356 u30 30) u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4655 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨(R u117 Z2844 117),Z6469,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4141 u86 86),(R Z7480 u47 47),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5094 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z5688 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3038 121),Z6740,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4285 u112 112),Z7661,(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),Z5216,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u78 Z2383 78),(R (R Z5849 u112 112) u120 120),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3339,(R Z6983 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z905,(R Z4486 u112 112),(R Z7834 u47 47),Z905⟩,⟨Z1790,Z5368,Z1790,Z1790⟩,⟨Z2678,(R Z6198 u31 31),Z2678,Z2678⟩,⟨Z3585,Z7190,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3805,(R Z7402 u31 31),(R u4 Z156 4)⟩,⟨Z1160,Z4686,Z1160,Z1160⟩,⟨Z1984,Z5534,Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z6526,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4168 u86 86),(R (R Z7522 u30 30) u31 31),(R u68 Z365 68)⟩,⟨Z1328,(R Z5127 u86 86),Z1328,Z1328⟩,⟨Z2213,(R Z5728 u120 120),Z2213,Z2213⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6794,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z618,Z4314,(R Z7703 u31 31),Z618⟩,⟨(R Z1499 u77 77),Z5257,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5982,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3385,(R Z7023 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z945,Z4518,Z945,Z945⟩,⟨(R u4 Z1831 4),(R (R Z5399 u112 112) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z6270 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3632,(R Z7228 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R Z7431 u47 47),(R u68 Z172 68)⟩,⟨Z1182,(R Z4718 u120 120),Z1182,Z1182⟩,⟨Z2022,Z5565,Z2022,Z2022⟩,⟨(R u121 Z2939 121),(R Z6577 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4194,Z7576,(R u65 Z422 65)⟩,⟨Z1368,(R Z5157 u86 86),Z1368,Z1368⟩,⟨Z2234,(R Z5792 u120 120),Z2234,Z2234⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6878 u46 46) u47 47),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z4374,(R (R Z7745 u30 30) u47 47),(R u78 (R Z703 u77 77) 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5301,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2599,Z6050,Z2599,Z2599⟩,⟨Z3491,Z7077,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z980 4),(R Z4596 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z6334 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3684,(R (R Z7261 u31 31) u46 46),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7269 u47 47),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4606 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1887 53),(R Z5447 u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2753,Z6358,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R Z7441 u47 47),(R u1 Z180 1)⟩,⟨(R u32 Z1191 32),(R Z5057 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2027,(R Z5571 u112 112),Z2027,Z2027⟩,⟨(R u121 Z2945 121),(R Z6594 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4212,(R Z7599 u31 31),(R u42 Z450 42)⟩,⟨Z1374,(R Z5164 u86 86),Z1374,Z1374⟩,⟨Z2239,(R Z5801 u112 112),Z2239,Z2239⟩,⟨(R u128 Z3198 128),Z6905,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4387,(R (R Z7760 u30 30) u47 47),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),(R Z5309 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,Z6070,Z2606,Z2606⟩,⟨Z3500,(R Z7091 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R (R Z7317 u47 47) u77 77),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z4641,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1945 u46 46),Z5479,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),Z6426,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3970,Z7463,(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R Z5079 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5672,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z6674 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z543,Z4254,(R Z7646 u30 30),Z543⟩,⟨(R u32 Z1395 32),(R Z5186 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2321 u47 47),(R Z5828 u120 120),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3256,Z6940,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z849 65),Z4419,(R Z7804 u46 46),(R u65 Z849 65)⟩,⟨Z1761,Z5339,Z1761,Z1761⟩,⟨Z2649,Z6150,Z2649,Z2649⟩,⟨Z3550,(R (R Z7141 u31 31) u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R (R Z7365 u31 31) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z4660 u112 112) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1968,Z5502,Z1968,Z1968⟩,⟨Z2865,(R Z6482 u47 47),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z335 4),(R Z4148 u86 86),(R Z7498 u47 47),(R u4 Z335 4)⟩,⟨Z1308,(R Z5101 u86 86),Z1308,Z1308⟩,⟨(R u42 Z2151 42),Z5696,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6761 u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4292,(R Z7678 u46 46),(R u68 Z580 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5226,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2439,(R Z5859 u120 120),Z2439,Z2439⟩,⟨Z3355,(R (R Z6997 u30 30) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R Z916 u86 86),Z4493,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1808,Z5384,Z1808,Z1808⟩,⟨(R Z2692 u60 60),(R Z6222 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3594,Z7196,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R Z7414 u31 31),(R u68 Z161 68)⟩,⟨Z1167,(R Z4694 u120 120),Z1167,Z1167⟩,⟨Z2005,Z5541,Z2005,Z2005⟩,⟨(R u57 Z2926 57),(R Z6541 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4176 u86 86) u120 120),(R Z7533 u31 31),(R u68 Z373 68)⟩,⟨Z1335,(R Z5133 u86 86),Z1335,Z1335⟩,⟨Z2220,(R (R Z5734 u112 112) u120 120),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4346,(R Z7720 u47 47),(R u78 Z692 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5278 u112 112),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5998,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,(R Z7037 u77 77),Z3418,Z3418⟩⟩,⟨⟨Z958,Z4530,Z958,Z958⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6298,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,(R Z7239 u31 31),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R Z7279 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4616,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5453,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z6370,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3878,(R (R Z7449 u30 30) u46 46),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R Z5062 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2032,(R Z5577 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z6614 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4228 u112 112),(R Z7615 u47 47),(R u78 Z478 78)⟩,⟨Z1379,(R (R Z5168 u86 86) u120 120),Z1379,Z1379⟩,⟨(R u42 Z2243 42),(R Z5807 u120 120),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3209,(R Z6913 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z758,(R Z4394 u112 112),(R (R Z7779 u31 31) u47 47),Z758⟩,⟨(R u65 Z1698 65),Z5318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6082,Z2610,Z2610⟩,⟨Z3506,(R Z7109 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R Z7335 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4647,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5486,Z1951,Z1951⟩,⟨(R u53 Z2817 53),(R Z6453 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4128 u86 86),(R Z7470 u46 46),(R u15 Z295 15)⟩,⟨(R u121 Z1268 121),(R (R Z5084 u86 86) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5678,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3015 57),(R Z6694 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4266,(R Z7650 u30 30),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z5196,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2332,(R (R Z5839 u112 112) u120 120),Z2332,Z2332⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨Z871,Z4477,(R (R Z7812 u46 46) u47 47),Z871⟩,⟨Z1765,(R Z5356 u112 112),Z1765,Z1765⟩,⟨Z2663,(R Z6170 u77 77),Z2663,Z2663⟩,⟨Z3568,(R Z7176 u77 77),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3793,(R Z7383 u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z4670 u112 112),Z1135,Z1135⟩,⟨Z1972,Z5521,Z1972,Z1972⟩,⟨(R Z2880 u64 64),(R Z6498 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4160 u86 86),Z7504,(R u4 Z345 4)⟩,⟨Z1316,(R Z5107 u86 86),Z1316,Z1316⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5703 u120 120),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z3088 124),Z6780,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4300 u120 120),(R Z7691 u30 30),(R u68 Z587 68)⟩,⟨Z1475,Z5233,Z1475,Z1475⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z5871 u120 120),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3373,(R (R Z7005 u31 31) u46 46),Z3373,Z3373⟩⟩,⟨⟨Z932,(R Z4500 u120 120),Z932,Z932⟩,⟨Z1816,Z5389,Z1816,Z1816⟩,⟨(R u124 Z2706 124),(R Z6238 u77 77),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3614,Z7200,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,Z7423,(R u68 Z165 68)⟩,⟨Z1175,Z4704,Z1175,Z1175⟩,⟨Z2011,(R Z5555 u120 120),Z2011,Z2011⟩,⟨(R u121 Z2930 121),(R Z6550 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z384,(R Z4184 u86 86),Z7540,Z384⟩,⟨Z1339,(R Z5139 u86 86),Z1339,Z1339⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6839 u30 30) u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4354 u120 120),(R (R Z7733 u30 30) u31 31),(R u78 Z696 78)⟩,⟨Z1597,(R Z5288 u120 120),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6014 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7053 u77 77),Z3430,Z3430⟩⟩,⟨⟨Z967,(R Z4540 u120 120),Z967,Z967⟩,⟨(R u68 Z1854 68),Z5419,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R Z6310 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3671,(R (R Z7248 u30 30) u31 31),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7290 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4626,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),Z5459,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2761 53),(R Z6386 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R Z7454 u31 31),(R u65 Z214 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5067 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2044,(R Z5583 u120 120),Z2044,Z2044⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6634,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z506 15),Z4236,(R (R Z7627 u46 46) u47 47),(R u15 Z506 15)⟩,⟨Z1387,(R (R Z5173 u86 86) u112 112),Z1387,Z1387⟩,⟨(R u124 Z2276 124),Z5816,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z6924 u77 77),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4404,(R Z7785 u31 31),(R u32 Z777 32)⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨Z2623,Z6122,Z2623,Z2623⟩,⟨Z3531,Z7123,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R (R Z7344 u31 31) u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4652 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1959,(R (R Z5490 u112 112) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2821 53),(R Z6458 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,(R Z4134 u86 86),(R Z7475 u46 46),Z317⟩,⟨(R u121 Z1276 121),(R Z5090 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z5683 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6734,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4272,(R (R Z7656 u31 31) u46 46),(R u4 Z557 4)⟩,⟨(R u124 Z1429 124),Z5206,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2346 u77 77),(R Z5845 u112 112),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3331,(R Z6973 u31 31),Z3331,Z3331⟩⟩,⟨⟨Z887,Z4483,(R Z7824 u47 47),Z887⟩,⟨Z1787,Z5361,Z1787,Z1787⟩,⟨Z2670,Z6190,Z2670,Z2670⟩,⟨Z3575,(R (R Z7184 u46 46) u77 77),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3800,(R (R Z7393 u46 46) u77 77),(R u4 Z153 4)⟩,⟨(R Z1155 u31 31),Z4676,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1976,(R Z5528 u120 120),Z1976,Z1976⟩,⟨(R Z2885 u64 64),Z6510,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4164 u86 86) u112 112),(R Z7512 u30 30),(R u4 Z352 4)⟩,⟨Z1322,(R (R Z5111 u86 86) u120 120),Z1322,Z1322⟩,⟨Z2198,(R Z5721 u120 120),Z2198,Z2198⟩,⟨(R u124 Z3092 124),Z6785,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z612 15),Z4310,(R Z7700 u31 31),(R u15 Z612 15)⟩,⟨(R Z1496 u77 77),(R Z5251 u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5966 u77 77),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨(R u4 Z1825 4),Z5395,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R (R Z6253 u30 30) u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3618,Z7220,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,Z7428,(R u68 Z169 68)⟩,⟨Z1179,(R Z4714 u120 120),Z1179,Z1179⟩,⟨Z2016,Z5560,Z2016,Z2016⟩,⟨(R u121 Z2936 121),(R Z6561 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4188 u86 86),Z7567,(R u1 Z398 1)⟩,⟨Z1349,(R (R Z5144 u86 86) u120 120),Z1349,Z1349⟩,⟨Z2230,(R Z5749 u120 120),Z2230,Z2230⟩,⟨Z3158,Z6857,Z3158,Z3158⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z4362,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u78 (R Z700 u77 77) 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5296 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2582,(R Z6038 u77 77),Z2582,Z2582⟩,⟨Z3477,Z7071,Z3477,Z3477⟩⟩,⟨⟨(R u4 Z973 4),Z4552,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5424 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z6322,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3677,(R Z7257 u31 31),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R Z7301 u77 77),(R u65 Z28 65)⟩,⟨Z1018,(R Z4633 u120 120),Z1018,Z1018⟩,⟨Z1924,(R Z5474 u112 112),Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z6414 u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3886,(R (R Z7458 u31 31) u47 47),(R Z250 u14 14)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5073 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2055,(R Z5656 u112 112),Z2055,Z2055⟩,⟨(R u121 Z2979 121),Z6654,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z529,(R Z4240 u120 120),Z7641,Z529⟩,⟨Z1391,(R (R Z5179 u86 86) u120 120),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5821 u112 112),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 Z3244 128),(R Z6930 u77 77),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z833,(R Z4408 u120 120),(R (R Z7792 u31 31) u46 46),Z833⟩,⟨Z1735,(R Z5333 u112 112),Z1735,Z1735⟩,⟨Z2639,(R Z6134 u31 31),Z2639,Z2639⟩,⟨Z3538,(R (R Z7133 u30 30) u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R (R (R Z7358 u30 30) u46 46) u77 77),Z88⟩,⟨(R Z1098 u30 30),(R Z4656 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1964,(R Z5495 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2845 117),Z6470,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z330,(R Z4142 u86 86),(R (R Z7483 u46 46) u47 47),Z330⟩,⟨Z1282,(R (R Z5095 u86 86) u112 112),Z1282,Z1282⟩,⟨(R u121 Z2126 121),(R (R Z5689 u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3039 121),Z6742,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4286 u112 112),(R Z7663 u46 46),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),(R Z5218 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u78 Z2384 78),(R Z5852 u112 112),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3341,(R Z6989 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z911 u86 86),(R Z4487 u112 112),Z7835,(R Z911 u86 86)⟩,⟨Z1797,(R Z5369 u120 120),Z1797,Z1797⟩,⟨Z2679,Z6202,Z2679,Z2679⟩,⟨Z3586,Z7191,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,Z7403,(R u4 Z157 4)⟩,⟨Z1161,Z4688,Z1161,Z1161⟩,⟨(R Z1998 u47 47),(R Z5535 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),(R (R Z6533 u30 30) u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4169 u86 86),(R Z7525 u30 30),(R u68 Z366 68)⟩,⟨Z1329,(R Z5129 u86 86),Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z5730,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6800,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z619,Z4316,Z7706,Z619⟩,⟨(R u78 Z1532 78),Z5260,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5986,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R Z7024 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z948,Z4520,Z948,Z948⟩,⟨(R u4 Z1833 4),(R Z5401 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z6274 u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,(R Z7229 u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,Z7432,(R u68 Z173 68)⟩,⟨(R u32 Z1184 32),(R Z4719 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2023,(R Z5566 u112 112),Z2023,Z2023⟩,⟨(R u121 Z2940 121),(R Z6578 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4198,(R Z7585 u47 47),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5158 u86 86) u112 112),Z1369,Z1369⟩,⟨Z2235,Z5794,Z2235,Z2235⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6879 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4376,(R (R Z7751 u30 30) u47 47),(R u78 Z704 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5302,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2600,Z6054,Z2600,Z2600⟩,⟨Z3493,(R Z7079 u47 47),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z982 4),Z4598,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5430,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R Z6338 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3686,(R (R Z7262 u31 31) u47 47),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38181 ok38181)
