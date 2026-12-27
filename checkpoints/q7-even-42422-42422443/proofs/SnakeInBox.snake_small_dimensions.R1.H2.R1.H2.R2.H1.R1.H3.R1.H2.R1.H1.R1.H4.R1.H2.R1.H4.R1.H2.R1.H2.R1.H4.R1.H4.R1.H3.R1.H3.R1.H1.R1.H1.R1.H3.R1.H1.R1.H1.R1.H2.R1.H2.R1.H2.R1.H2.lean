import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s14775 : Store4 := (node (node (node (node (node (lf 548875) (lf 954875284611965122) (lf 1657385143260479568) (lf 9298122885732774887482)) (node (lf 117110136283283) (lf 936862535504150670) (lf 141304358887615) (lf 5682263784414951669772)) (node (lf 794657) (lf 5973401685) (lf 3490135) (lf 17181081620)) (node (lf 4228276247) (lf 57731273252903) (lf 117660227125306) (lf 13289062470))) (node (node (lf 109962438312080) (lf 5436416071) (lf 1859795) (lf 8486529211176512684116)) (node (lf 5972893717) (lf 941365585509941392) (lf 3383707) (lf 12349177868)) (node (lf 98967322140834) (lf 190221820510282) (lf 3408231) (lf 936849887898239002)) (node (lf 103916399583387) (lf 1049465172316979368) (lf 139653010145376) (lf 17181409340))) (node (node (lf 13691363466) (lf 630859) (lf 16443547861) (lf 1044959918455324698)) (node (lf 3959644171) (lf 119311307530437) (lf 3178789) (lf 101164599984142)) (node (lf 3959775267) (lf 53332690018337) (lf 3424633) (lf 101165807943712)) (node (lf 139100906021045) (lf 1958115) (lf 116562057658446) (lf 127557308317776))) (node (node (lf 1204243) (lf 1062963875027697804) (lf 208915598835772) (lf 1022431477910601798)) (node (lf 10805797007) (lf 48934106488855) (lf 3408193) (lf 8560009907512451268628)) (node (lf 103916265447603) (lf 843875) (lf 1474612) (lf 846777896021753892)) (node (lf 175926021685280) (lf 16980484301) (lf 138553901154406) (lf 175926021685280)))) (node (node (node (lf 1597579) (lf 56630687948871) (lf 2023669) (lf 8412643151291691417676)) (node (lf 116560313360530) (lf 1071970524325265550) (lf 1153061709118554302) (lf 1153002877862707212)) (node (lf 2617548835) (lf 103971162662587912732344344) (lf 3391835) (lf 936849887629803542)) (node (lf 12416614568) (lf 131407143297191) (lf 139650460008506) (lf 140751448506448))) (node (node (lf 10403029131) (lf 7047094345) (lf 2007157) (lf 9298194966416557129828)) (node (lf 12416393367) (lf 5839167571) (lf 3326217) (lf 855760901323079692)) (node (lf 127004935774371) (lf 1558297153620230170) (lf 3285391) (lf 104463939911706)) (node (lf 9224227824150620029082) (lf 893027) (lf 117659824472116) (lf 127556100358206))) (node (node (lf 148439304364042) (lf 13758980235) (lf 17114783959) (lf 15235022880)) (node (lf 2214813717) (lf 119311307415701) (lf 3424565) (lf 9530228750)) (node (lf 102266058326154) (lf 1585320401457315872) (lf 3375485) (lf 8560136014899087638560)) (node (lf 16912982202) (lf 1859787) (lf 126457662455886) (lf 127557845188696))) (node (node (lf 10403094675) (lf 52232238784583) (lf 141304224653501) (lf 1022435876628267088)) (node (lf 12819112079) (lf 119311441748167) (lf 3342661) (lf 936849887495585812)) (node (lf 99517816152213) (lf 1892579) (lf 1736788) (lf 12349390886)) (node (lf 14161584323) (lf 909391) (lf 8264979113515059462196) (lf 14161584323)))) (node (node (node (lf 106663500726410) (lf 127008023109831) (lf 2007219) (lf 8412724216084984234060)) (node (lf 118207768879251) (lf 6510223439) (lf 17249059068) (lf 84671790792716)) (node (lf 11476983971) (lf 123709622493385) (lf 3539291) (lf 8560262110191096102934)) (node (lf 1531963) (lf 1908841) (lf 123159127523406) (lf 2097336))) (node (node (lf 11476787339) (lf 14564270279) (lf 958517) (lf 15234875406)) (node (lf 14563877013) (lf 14430150867) (lf 3260687) (lf 118756651761676)) (node (lf 15436406946) (lf 69825498701911) (lf 3482023) (lf 118757591285786)) (node (lf 1548349) (lf 811083) (lf 116560715481146) (lf 17181474884))) (node (node (lf 113259362508938) (lf 44535388872717) (lf 25233883224) (lf 15235072038)) (node (lf 4093861909) (lf 972894631594852500) (lf 3359035) (lf 82473304375316)) (node (lf 12148170915) (lf 123709622460577) (lf 3506557) (lf 1153035864554209312)) (node (lf 8523341883) (lf 9224444023323630321834) (lf 138552693194836) (lf 15570108510))) (node (node (lf 12013723795) (lf 100949364644900102929465414) (lf 1139548161054703804) (lf 15235481688)) (node (lf 12819030159) (lf 135804250415255) (lf 3440975) (lf 1153024868632461332)) (node (lf 134702591025301) (lf 57731139018789) (lf 1884262) (lf 972880885953790012)) (node (lf 1613893) (lf 17114718439) (lf 8486529193584326639668) (lf 1613893)))) (node (node (node (lf 1646737) (lf 1035945575865450695) (lf 2023603) (lf 9298122896727891165262)) (node (lf 1677910037) (lf 114912858316945) (lf 3195139) (lf 1153009474932572172)) (node (lf 1315106070263537698) (lf 1008925627905638552) (lf 3490145) (lf 87971265249306)) (node (lf 105016045559987) (lf 860233) (lf 126458065109076) (lf 936852082894962748))) (node (node (lf 1155085) (lf 15638012101) (lf 7852433461) (lf 15234940950)) (node (lf 1269787) (lf 14430134419) (lf 3211543) (lf 1153009475066789902)) (node (lf 12416524453) (lf 69825364418639) (lf 3506547) (lf 846777895753318432)) (node (lf 8389107771) (lf 1958125) (lf 113263388508236) (lf 17181491270))) (node (node (lf 10805715085) (lf 130305886822541) (lf 2056379) (lf 1022424880169648188)) (node (lf 4093911053) (lf 1761367) (lf 3506491) (lf 1153006176934510612)) (node (lf 837768498751226002) (lf 123709555343520) (lf 3408255) (lf 127554087092256)) (node (lf 516157) (lf 8389501029) (lf 139652339056726) (lf 516157))) (node (node (lf 7748434236364146507923) (lf 114912858267791) (lf 210015244501054) (lf 15571116136)) (node (lf 104464343285902) (lf 1108004270018969750) (lf 3342673) (lf 114359142055956)) (node (lf 9002857885867424759956) (lf 9003074085041039229092) (lf 117659824472116) (lf 936853188446388286)) (node (lf 117111747289283) (lf 909417) (lf 7822347331036307374138) (lf 117111747289283))))) (node (node (node (node (lf 1161964990027153418) (lf 1026932878649893058) (lf 958547) (lf 8412724206189379584058)) (node (lf 117110136316053) (lf 8781587041621250719886) (lf 140204310388927) (lf 5903624713299868942348)) (node (lf 15100813465) (lf 6510288983) (lf 3178841) (lf 84672461881366)) (node (lf 4228177943) (lf 13208364209916567371846) (lf 123157785346106) (lf 108863999950918))) (node (node (lf 1006739467) (lf 7047028807) (lf 1859763) (lf 8486529212276024311894)) (node (lf 5972959257) (lf 1008921229322190992) (lf 3178761) (lf 103363488743436)) (node (lf 125355601207458) (lf 190221820510234) (lf 3457383) (lf 12349292570)) (node (lf 105015911276699) (lf 128108541313192) (lf 139653278580836) (lf 114361960628286))) (node (node (lf 13691388045) (lf 647243) (lf 16443547829) (lf 1022407286104293408)) (node (lf 12550627475) (lf 119311307530389) (lf 3162407) (lf 108861181181966)) (node (lf 3959775243) (lf 53332689952801) (lf 3449251) (lf 140749837697056)) (node (lf 12685099188) (lf 2056431) (lf 117661569302606) (lf 17181573200))) (node (node (lf 1543675923) (lf 1062962225558880396) (lf 208915598770236) (lf 1022435875957178438)) (node (lf 12819112091) (lf 52232641372183) (lf 3522881) (lf 1153009475469443092)) (node (lf 101716973740181) (lf 811075) (lf 1523770) (lf 936849888569327652)) (node (lf 4765294659) (lf 138554371768524) (lf 139654889193596) (lf 4765294659)))) (node (node (node (lf 1335443) (lf 12027664488512367419458) (lf 2056437) (lf 9298086866831360507980)) (node (lf 116560313385109) (lf 1712209) (lf 1148555360443678910) (lf 82472767504396)) (node (lf 11208532131) (lf 123709622509781) (lf 3440987) (lf 12349259798)) (node (lf 12416614552) (lf 9076870068535266394310) (lf 117661435084876) (lf 14497022040))) (node (node (lf 11476770955) (lf 7047159881) (lf 1024117) (lf 1022420478901846028)) (node (lf 14563877015) (lf 696403) (lf 3178765) (lf 108861046964236)) (node (lf 11275657378) (lf 6510338135) (lf 3375473) (lf 855768597904474138)) (node (lf 9224227824150619963546) (lf 893003) (lf 138550545711156) (lf 17181425726))) (node (node (lf 18120032271) (lf 13893198019) (lf 16577781975) (lf 1044959918857977888)) (node (lf 2214813709) (lf 134704738771093) (lf 3359031) (lf 17181032462)) (node (lf 434227) (lf 1585320401457250336) (lf 3391869) (lf 1153024869437767712)) (node (lf 16912982196) (lf 1859755) (lf 138552290541646) (lf 17181638744))) (node (node (lf 12013707411) (lf 44535523106831) (lf 1153060609606975724) (lf 15235416144)) (node (lf 10403111055) (lf 119311441748119) (lf 3211591) (lf 12349243412)) (node (lf 103916265447589) (lf 1859779) (lf 1753174) (lf 855787295641944124)) (node (lf 13624729795) (lf 8523735143) (lf 8265105214304626065460) (lf 13624729795)))) (node (node (node (lf 17717329944) (lf 963883583378350274) (lf 2056439) (lf 8486529206778466173004)) (node (lf 14429659287) (lf 6510223437) (lf 141304291885280) (lf 6936696424625011425292)) (node (lf 12013854883) (lf 123709622493337) (lf 3244383) (lf 17181098006)) (node (lf 11584834534455804051498) (lf 7047274597) (lf 138552290541646) (lf 17181376606))) (node (node (lf 11476885643) (lf 15638012103) (lf 8389566565) (lf 15234924564)) (node (lf 12416458905) (lf 14295916739) (lf 3326223) (lf 9396011020)) (node (lf 11342766245) (lf 6376054863) (lf 3359091) (lf 10335535130)) (node (lf 499771) (lf 811051) (lf 117660227125306) (lf 114362497499206))) (node (node (lf 9731956877) (lf 12249124497688531386436) (lf 25233784920) (lf 124807187726396)) (node (lf 4093861901) (lf 1098997070630109332) (lf 3391803) (lf 5903651739295679725588)) (node (lf 12148170899) (lf 141302345441441) (lf 3539325) (lf 118757993938976)) (node (lf 1040447) (lf 893029) (lf 139652204838996) (lf 2097246))) (node (node (lf 14161207443) (lf 100949364644899552838074382) (lf 2089087) (lf 124809066037336)) (node (lf 87971266216078) (lf 1108004270019068102) (lf 3457359) (lf 104463537258516)) (node (lf 103915996881045) (lf 107598678076773038304280644) (lf 2064508) (lf 12617973820)) (node (lf 55531042086981) (lf 16040911055) (lf 9372080995515052818484) (lf 55531042086981)))) (node (node (node (lf 1384601) (lf 1035945575865442498) (lf 2056419) (lf 8412724217184495861838)) (node (lf 2214797335) (lf 123709085573321) (lf 3416479) (lf 91268860657676)) (node (lf 99517145063587) (lf 977398781112287384) (lf 3514795) (lf 8560009910810986151962)) (node (lf 105016045559979) (lf 128108541542600) (lf 139652204838996) (lf 118759872987196))) (node (node (lf 147339658502154) (lf 14564335817) (lf 16980549861) (lf 124804636852246)) (node (lf 3959644179) (lf 1744981) (lf 3227927) (lf 891813890819145742)) (node (lf 15637749925) (lf 12913288357932668993614) (lf 3252619) (lf 855785095008075808)) (node (lf 499765) (lf 1941731) (lf 116561923440716) (lf 140750776680518))) (node (node (lf 14026940557) (lf 1062963875027697860) (lf 2072701) (lf 1022431477239513148)) (node (lf 4093812749) (lf 48934106587159) (lf 3522875) (lf 828750302298767380)) (node (lf 1482805) (lf 140752589619360) (lf 3441023) (lf 17181179936)) (node (lf 4228358177) (lf 8389501005) (lf 126459138850916) (lf 4228358177))) (node (node (lf 1220629) (lf 113813078204559) (lf 1720444884026638398) (lf 2097379)) (node (lf 104463940632718) (lf 1108003719927611542) (lf 3391829) (lf 118757188632596)) (node (lf 9002839869819446395028) (lf 9003056068993060733092) (lf 123157382692916) (lf 12752191550)) (node (lf 125908377182403) (lf 7315726417) (lf 8265069188806141919290) (lf 125908377182403))))) (node (node (node (node (lf 1204363) (lf 1026937276696404162) (lf 679987) (lf 9371954898024021098554)) (node (lf 98966248267922) (lf 1071971074416656526) (lf 1153061709118619886) (lf 6936642381429482881036)) (node (lf 15100813457) (lf 5973401673) (lf 3277145) (lf 828750302432985110)) (node (lf 170428463464486) (lf 13208364209916567371814) (lf 126456320278586) (lf 13960151120))) (node (node (lf 1812062219) (lf 7047028805) (lf 1728691) (lf 8486529217773582450784)) (node (lf 10268893333) (lf 1008921229322158224) (lf 3227913) (lf 1153024868095590412)) (node (lf 1026919682362613922) (lf 190221820444698) (lf 3506535) (lf 7674692296060883664922)) (node (lf 105015911211163) (lf 128108407095464) (lf 139654889193596) (lf 118760007204926))) (node (node (lf 1171471) (lf 13893214411) (lf 16443416757) (lf 124806919094304)) (node (lf 12550627467) (lf 117112149942421) (lf 3260711) (lf 1153030365788028942)) (node (lf 12550758563) (lf 53332287299617) (lf 3187075) (lf 7674692299359418548256)) (node (lf 138551150198964) (lf 1958091) (lf 123159127523406) (lf 140751447769168))) (node (node (lf 1812127763) (lf 1062963875027648652) (lf 1711436585663037500) (lf 15235334214)) (node (lf 10805764239) (lf 12617996333166656897094) (lf 3547567) (lf 91269397528596)) (node (lf 103915996995749) (lf 811043) (lf 1671244) (lf 846777896155971622)) (node (lf 13356277955) (lf 909415) (lf 7600896326860307644468) (lf 13356277955)))) (node (node (node (lf 1597587) (lf 118211393151171) (lf 2007267) (lf 8412670172889455689804)) (node (lf 1237015) (lf 5436465229) (lf 141304359002337) (lf 5903651734897633214476)) (node (lf 11476967587) (lf 119311441764553) (lf 3473755) (lf 103364159832086)) (node (lf 12416516248) (lf 9076870068535266394278) (lf 123158993305676) (lf 1507422))) (node (node (lf 13624254603) (lf 13490512069) (lf 958565) (lf 15234859020)) (node (lf 10805780629) (lf 712787) (lf 3162383) (lf 114358605185036)) (node (lf 126455112851618) (lf 6510338127) (lf 3408241) (lf 108861986488346)) (node (lf 9224218816401005428890) (lf 892971) (lf 139650057355316) (lf 140750239809598))) (node (node (lf 13892722831) (lf 13893197963) (lf 206715971502168) (lf 1022420480512458788)) (node (lf 4093911067) (lf 134704470204565) (lf 3408183) (lf 140747018584078)) (node (lf 483379) (lf 1585320401054597152) (lf 3416479) (lf 114359947362336)) (node (lf 1564735) (lf 2056395) (lf 117661971955796) (lf 1044953867785846872))) (node (node (lf 14161191059) (lf 52232238784527) (lf 9445872513900345131196) (lf 124808529166416)) (node (lf 12819062935) (lf 135804250415303) (lf 3260743) (lf 7674692292762348781588)) (node (lf 103916265447573) (lf 1859747) (lf 1835104) (lf 891816092660973628)) (node (lf 14161600707) (lf 7449927759) (lf 9371909858729212428340) (lf 14161600707)))) (node (node (node (lf 1253521) (lf 1035941177416278210) (lf 2023651) (lf 8412679181188222074958)) (node (lf 14429642899) (lf 12396644407632502292552) (lf 17249059040) (lf 87970325725196)) (node (lf 12013887651) (lf 1008925627905638600) (lf 3375457) (lf 140747555454998)) (node (lf 11584834534455804051482) (lf 860263) (lf 139651802185806) (lf 104466221613116))) (node (node (lf 13624369291) (lf 14027399365) (lf 8389566549) (lf 1022425977131155478)) (node (lf 14563942553) (lf 14295916691) (lf 3227925) (lf 127552744914956)) (node (lf 12416524455) (lf 8523604055) (lf 3391859) (lf 127553684439066)) (node (lf 8389107771) (lf 614443) (lf 125356808634426) (lf 8560262136579375169606))) (node (node (lf 10805715087) (lf 112713566560397) (lf 2072827) (lf 1507427)) (node (lf 2214764557) (lf 1098995421161226388) (lf 3440955) (lf 6936669407425293664276)) (node (lf 12550824099) (lf 141302345375905) (lf 3359103) (lf 1153040262600785952)) (node (lf 8523341883) (lf 1024109) (lf 125358687682646) (lf 17181769832))) (node (node (lf 12013756563) (lf 114912858300559) (lf 210015244632158) (lf 1044959922616074328)) (node (lf 104464343318678) (lf 972895731106496662) (lf 3490127) (lf 855765299369590804)) (node (lf 6936804533563976614036) (lf 128108474179749) (lf 2080894) (lf 103366441812028)) (node (lf 11953868503918762827842) (lf 17114718415) (lf 7600977394952135344186) (lf 11953868503918762827842)))) (node (node (node (lf 1646745) (lf 1646665) (lf 2056403) (lf 8486529207877977800782)) (node (lf 5972893719) (lf 123709085573265) (lf 3514795) (lf 846777894411141132)) (node (lf 125906229436579) (lf 1008925627905540248) (lf 3391845) (lf 91269800181786)) (node (lf 105016045559963) (lf 128108541542568) (lf 139652339056726) (lf 12617236540))) (node (node (lf 9664831626) (lf 15638143177) (lf 16980549845) (lf 1044959918186889238)) (node (lf 483355) (lf 48933972254741) (lf 3277079) (lf 936849887092932622)) (node (lf 15637881001) (lf 1843297) (lf 3375481) (lf 936849888300892192)) (node (lf 1024061) (lf 1941707) (lf 123158993305676) (lf 118761215164496))) (node (node (lf 14027071633) (lf 936861435992506508) (lf 208915598835820) (lf 15235252284)) (node (lf 1279055281669750804) (lf 52232775721031) (lf 3350935) (lf 6936696429023057936404)) (node (lf 33538661720085) (lf 140752589553824) (lf 3506559) (lf 140748226543648)) (node (lf 516129) (lf 16980484325) (lf 138553766936676) (lf 516129))) (node (node (lf 5704687637) (lf 131405532684431) (lf 141304358953199) (lf 2097403)) (node (lf 1318945) (lf 1777753) (lf 3424597) (lf 9932881940)) (node (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 112162668904506) (lf 1044939579503476798)) (node (lf 117111747322053) (lf 893033) (lf 9298086856935755857978) (lf 117111747322053))))) (node (node (node (node (lf 1335435) (lf 1026937276964839618) (lf 1666395640378834994) (lf 7896134317226884448332)) (node (lf 116558434312338) (lf 1071971074416623758) (lf 1153061709118619838) (lf 81373255860236)) (node (lf 123156108083344) (lf 6510288981) (lf 3359067) (lf 846777895082229782)) (node (lf 170428463464470) (lf 131407277777095) (lf 138550948364346) (lf 114361558089808))) (node (node (lf 9597722763) (lf 5973352521) (lf 9224480056518695862450) (lf 9371972933313251541088)) (node (lf 10805780631) (lf 1008921229187940496) (lf 3260681) (lf 104463000387596)) (node (lf 161635054706722) (lf 190221015138330) (lf 3457387) (lf 103364428267546)) (node (lf 9224227824150620029098) (lf 909421) (lf 116560312827956) (lf 12751454270))) (node (node (lf 18119516170) (lf 13758980291) (lf 17114783975) (lf 1022424878290599968)) (node (lf 102264984453258) (lf 134704738771141) (lf 3375413) (lf 114358739402766)) (node (lf 12550758539) (lf 1585320401457315920) (lf 3219847) (lf 103364830920736)) (node (lf 138551150198964) (lf 1958059) (lf 125358150811726) (lf 14496284760))) (node (node (lf 10134659219) (lf 1695823) (lf 141304224719037) (lf 124807858077766)) (node (lf 12819112087) (lf 12617996332616565440534) (lf 3195205) (lf 846777894948012052)) (node (lf 103915996995733) (lf 1876195) (lf 1687630) (lf 936849888703545382)) (node (lf 13624713411) (lf 1040495) (lf 7822257255745224917044) (lf 13624713411)))) (node (node (node (lf 1597603) (lf 127008023044291) (lf 2007251) (lf 8486457149184428113996)) (node (lf 1252047977019793426) (lf 5436465225) (lf 141304291885280) (lf 6936669403027247153164)) (node (lf 12013838499) (lf 123709622509721) (lf 3490139) (lf 104463671476246)) (node (lf 101716906541208) (lf 9076870067985174806694) (lf 139651667968076) (lf 15570763880))) (node (node (lf 10403045515) (lf 14027399367) (lf 958549) (lf 124806918946830)) (node (lf 12416393365) (lf 679955) (lf 3244303) (lf 936825694615896076)) (node (lf 15436415143) (lf 8523620447) (lf 3457393) (lf 114359544709146)) (node (lf 9224227823600260169882) (lf 909387) (lf 113262180548666) (lf 1153030369411907652))) (node (node (lf 13892706443) (lf 1679437) (lf 25233883240) (lf 15235055652)) (node (lf 1812111373) (lf 1098997070630109380) (lf 3424567) (lf 828744804740546580)) (node (lf 12550840499) (lf 141302345441489) (lf 3441021) (lf 936836689732173856)) (node (lf 516155) (lf 1663147) (lf 125358553464916) (lf 140751984640088))) (node (node (lf 10403111059) (lf 52232104501263) (lf 1153060609606975676) (lf 1044959922079203408)) (node (lf 12819062927) (lf 119311441649815) (lf 3457357) (lf 103364025614356)) (node (lf 101716973625493) (lf 1876069) (lf 1867876) (lf 936852088934760508)) (node (lf 8338874188302428700867) (lf 8523735119) (lf 9371954894725486215220) (lf 8338874188302428700867)))) (node (node (node (lf 1384593) (lf 1035945575462789314) (lf 2023635) (lf 8486466157483194499150)) (node (lf 117657945956498) (lf 123709085573325) (lf 17249042656) (lf 8560009903114404757516)) (node (lf 8338730055520019054755) (lf 8265118743802991411352) (lf 3440993) (lf 6936696432321592819738)) (node (lf 11584834533905444192282) (lf 860261) (lf 117661971955796) (lf 114361826410556))) (node (node (lf 7453250302387237781643) (lf 14564270277) (lf 8389566517) (lf 1022435872735952918)) (node (lf 14564139161) (lf 14430134467) (lf 3162391) (lf 17181016076)) (node (lf 15637749927) (lf 8523604047) (lf 3424627) (lf 17181130778)) (node (lf 4094124085) (lf 13355938164704931299370) (lf 138550948364346) (lf 13288325190))) (node (node (lf 14026940559) (lf 114912724033677) (lf 2089211) (lf 1859768)) (node (lf 4093911061) (lf 1098997070629994644) (lf 3473723) (lf 84672327663636)) (node (lf 12550824083) (lf 140752589619408) (lf 3383707) (lf 10738188320)) (node (lf 17114325179) (lf 893005) (lf 138552827412566) (lf 17114325179))) (node (node (lf 14161240211) (lf 131405666967751) (lf 210015244632126) (lf 1859678)) (node (lf 104464343318670) (lf 1108004270019068054) (lf 3178833) (lf 108861583835156)) (node (lf 9002857885867424759972) (lf 9003074085041039229124) (lf 102266661453876) (lf 140750106329148)) (node (lf 11953940565911115726917) (lf 139654017630414) (lf 8265060181606887161914) (lf 11953940565911115726917)))) (node (node (node (lf 1646761) (lf 4899528773) (lf 2056371) (lf 8486466160781729382484)) (node (lf 2214797333) (lf 1008921229322191048) (lf 3547567) (lf 936849886958714892)) (node (lf 125906229469349) (lf 1008925627771322520) (lf 3359079) (lf 846777895350665242)) (node (lf 103916399648923) (lf 1049465172316979368) (lf 125359358771296) (lf 127555966140476))) (node (node (lf 112159850864778) (lf 1663051) (lf 16980549813) (lf 15234973722)) (node (lf 3959644179) (lf 12544308436063486623764) (lf 3490077) (lf 12349194254)) (node (lf 1400875) (lf 53332690018385) (lf 3408249) (lf 12349341728)) (node (lf 8389107765) (lf 1941675) (lf 139651667968076) (lf 13959413840))) (node (node (lf 936836693155233932) (lf 8707800064226900869260) (lf 1711436585663037500) (lf 15235317828)) (node (lf 10805797015) (lf 52232775720983) (lf 3375425) (lf 87970862596116)) (node (lf 11363716799950764785684) (lf 827491) (lf 3539327) (lf 1153049058693939232)) (node (lf 499745) (lf 15906676941) (lf 139653278580836) (lf 499745))) (node (node (lf 10182981059645284720658) (lf 1071971074416656582) (lf 141304358953151) (lf 17180680286)) (node (lf 270361) (lf 53332287348821) (lf 3424599) (lf 127553281785876)) (node (lf 9002857885867424645268) (lf 1892455) (lf 113262180548666) (lf 936857586492899398)) (node (lf 125908377247941) (lf 860241) (lf 7896161328929044070458) (lf 125908377247941))))))
set_option maxRecDepth 524288 in
private def p14775 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x31a254c4a9024d232603a8426918f043c092416982d20212462c13302550dd61ba83a491870b2404348c180d2021a45fc029007d22f610883a291770a9445cc01506391fa642288a705e602543f448b789ce113a1d3c335074d22d6251853c916702bc0b6818e91630094024466f844e19ba457c0af02f922b600e801f0319229600b88a49157005c00a818e915302a40c648a7908a0bda452c0150319146e116851a9147139c2ad45558162022a231c55508c50aa617f807d05520afa450c0590085227e1f983d0913b014c021446d887e07040a7846d077e06b244dc07d02bd226621584608693145c1a44897878e06ba44ac445084d224e1f9844b04220e2a448c23d0749223e21f846c875b0eb422f488d833e109a445c44306ed22260a781a8910f051c0d54437837e10dc230488589ce1142441c4a5095d220600f801b063d21fe0a6819490fb04d4097487b85a60b44220820290f302cc0c64877837a118a43ac015054d21ce224848a90e3005418f486f838211c2436c4e709a921ae0a7842688f3143c219c55d08f10f661ec843308b921a6015803c8fcb0aac16b4475888e0fc424243a788560e9c19083ab075e11742aa847485af10d416b83a7064215643f2486786060d22432c00702b1218e287832290c30e4417e844c90bf043c090485d87c60f4242dc1e50425209e22f8827032921661f88447046208f41c5485787e2111c1c7838b026e0e9242ac1370255214e0b1808490a30f7421d846a909f0e0c22684fd89fa14f2203c50f080d15361ee854c909b126c29f481d82720632347c13d0745157e40280848aaf0a5c1ae42d78a12126c16b454d88760dda2a3c297048a15161ef881c8a87090441143db87b611722a0c3df088207fc1bb453b87ba202a29cc3e108d914ce1fa854a8a630f84235452f860e0d1a294c2410641147e12183208a3b0fd424244f189e213fc1724281878a0a0228dc1e5042d138e19b84e28943035c3474373815e12821afc35f06e50e161b0838489f7153427d45018a9a1472251c557094513f62ab851e8997155c26544c58a521312258c529096113b629484ec897714ec25d44b58a7612d227cc51b0a0112fe28d84be876f14c41db44e98a6214ba273c5430a8113262a184c889cb150c27e44dd89ba13a226dc4dd09f1000e2a380028987151c27344a98a8a130a203c539080d128e2998406802712a400944998946004a001c499000511ee26d84e50abe11ea2a5c4570a950e7622a839c86730fbc19c480388b2200a3ffc1330ffd212e014803c890f115c243448988ae1222242c4570909122e22b848a835f11640d7446f88aa11ba08bc36d022d07be1b581ee871f0da41c7437986ce0de21bdc36706f50e361b4838c87170da41c541a788b2069a0d4c459035106ae22c81aa835b11640d6437d86ce0df2238c45508e111b622a846c88d711542354849884e01e442148478796051c0a28427108b0adc15c801090870f2c1e48037101920ce004824d1065210605a8106907f032406a8690907b0914142483b8dfa035435947db84861f6a3ecc7d903c113ce29884f28e2f0cd423a46938d1e1a4c06787168d1f032406a868e9073056421344ad8a8a12b402444a58a761294009483785de03e2281c503096f151425b45358a9a14d4203483580c6023a419c2170511133e2a184ce8a6f150c29b84068a0b151425644b98972023a253c013094e141216bc7db086a0eac22e42d185a2103c16b483183da0794167482f803a0a923f5c4db09ca14421a5c34b0a0f1fac283480b88aa202a27fc54309fd13d628d84f4905b139426d482b84760bd2291c5310a4520a60e98806904f1fb42a44193839e064a412c33d092d208e156832b06410e0e10483829043091412d481f894e004a40dc13b0745149e185881a876f149c1db454b8892121224dc49b0a9520760ff825a90370ac417b48198aae141a3f2c3af08e9146622c87e4893b127428c481783a61e9a40ac3e708e90c6621e82d2862b0c5400e831885670acc15a801085f311640eb848a85eb0be420b82f490270934125801087d711742aa83eb08ed143e24e850e90230cdc12183ef080611d4151c2a3064114262a68508901f0924123801085470a8c284480d86d60db40084339867211d2277c53109dd14ae3eb852a900f0f9c23b4555900e15520c9c14d0325202e21e846a9013141c403c5570a91129e29484a682ff079410a417582ea10440bf480580da01ac2134803829e069a400c419084a0bca1c4c36907120f423ffc10b02451ff60f5824504251fee116822f04b51fe605b823d0fe91fde12283d08feb04d401047f380d202123f8c069015e02123f7c23300411d7e3af83ff0ea113461b48457088e109a250c06902de0212232c45507ba10ec23643a9875211942a484a109a214cc0c983b3080d0ea61d483ad080e064c29b854309a91fb62ab84d08fd7155c28a42a38936156214fc29f00320a8a3f4c20d00211f9e0a7817c86ef0d9c1bb47e5835206ac20883bf08e1138e1f78474893f127c27147e386ce07fc1be44d38a9a134a3f0c23907450e9e28385090942126c2a4855908ba0e9c23a47df895a151427b418b860e11420c4c18b003606223eec303086211423edc2ab06411f6626f87d78aae15521cec43d08e10e6e1cd801f0739) (ReplayFast.packedGroup 6 0x1a8c06a87469333036c3a3499784860ca24cac2970509096620c848a84ab095412c83d08e430aac4c8469f8e421a7c065873c93271c8c39f80cb0d41264612083268e771dac0ef873a931f0ee41e2825a931b0f84410495392a606b24c5c11d022d0c06180845093131c8c39f80c90dd5261e3758723130b033c3504983803e0c6a4c0c05b1095240e00f812c806b00d4014826089fb13f42b9484f84660dda27ec48d0ae90806100837792060e8c1bb438587ca0e541c284fd089d14d615585348fc30de43f0837c8e2f10bc42742a38e2e0ab419a82a292ff00a402048e9881223a24bec04d050125ee457817691cf0e5c473880692f308cc10948a39146201a310c3970c4122f611988bc908f11644234963844e258a3f3c4430fcd1ae609e86b891ab08f446a48c587e223120b8c0af02e125b6055896c92ab07044aa4159816a0562461c0b111850dd609d837486bf0f4c1af438387da0e0a41ac099106925de05688c0804f014c01344c1888e13024bac3e10739216e116885a82ff08b40bf48c5888e21520a9c153118925ce05e832492e30cdc192496f847a0c7a4b6c2f1012d253e100894f04091266113849892d7016c021496988820dea4b3c23b06350b361f08470858b0b141668426894b0274252488b8242222c091404b84da012a4b2c3bd0509258e19f826d0529258602e810692bf215c1cd4115822a05224aec05d1081256e058831e92b3015c0284033806a00cc1e8495780ba0a9a01fc05b007d23160a880108217042c46242538482094a435c45910d5204e0a88153102522e600c88b8921f0f744874955900610fc4a9c3bf08e125461b583670409252602c884a909f0c0442747fd8502146c4a487fd07e60a12464c07711911f8e1cd83df87be1f8a488c01b1221253e1ef8378926b08c40104025804a24d24a6c05b000a00fe12b803e9107220c458494b816a0c7a4a4c1e5045a08024a3c449126525161de8288928708c4109494180de025a3f7c13b0fdd24fe0338096927b0fd4244415984760d4418e410f821e056249dc805010d08861108269052924e600a8019063a0ac418f41e783ce080a49bc077018d24160b687f0805700ac01683d0826704cc482493584d60122461c069118513ae21e846e89870ac417d421f80b200820fac23b069e0a9a0f1c21f03c6082c0fa84c309d524ce1fa848a905f0054417437584720dd2498c21904360064497c00900a11a0609e813906f1063e00a8019063505c60b8818e8943128434080cd0d0918861ca86208be30d9c1b483950be112ae25584988ca7077c329492d803a2342052c0a500ce021a457c189115e0632092c16f0249009e0138050925712f404744bf803a12fa311c3ff0cd5183e1b38369072e188a295c3d30a5512fe00f818e832b02b404540dd832a037425f84d88c1b183c1c9860c8a07027416f8309811e140c184492980d20222485c0a5121504961b3836d024918961ca83970c49249e002803e8c8f0dc432349258136023a491c41508420bda490c04d0509247e1b383690735247611e83a1027a195a48dc66b068a19c2191c32b055a0c8a45dc23b11751376057808a83ef004c26e81f6923308d402d8257054d245e31680d50c6519ce324862d01aa032c31988ff0c7d049609c81248c77199c33982e10c7524560348913805220321cfc36706d2007400d839e9223005c083490f887611c2253c4a70611243608981589217019c04242b5856a025a484c0ab05de08c418d490780ce029404b4905821604820aac43d0a6105160aa8145034d21561c788550715240e1be813b06ed240614982910b7123fe05887f286bf10b41af42d785560cdc16b48fd86d2112c44a488f8382223a44ac2b111290ce6194850f0aba0ce21c1c36107052026404832691f71174404851e8a5f0fd417c45078a0e14ba226c45d109a1132427c3e906c20e5442748f98422112c17948f7872e113247ac397089d1f8e22087e291e7153c27388f1872a113a477c8e5089923b61fa827e8947052c251480b891a202a475c13d031914ae1f383970a5611da410c297104123a620c81768fcf07fc1ef837d02e60b52296c14f0fce05dc05780868a03140429648e7916e156a1afc39706bd2396280853e91c707fc16a452b8a561002470c29f054e015c14440918016001404888a6913f085c10987fd113d237e04b88dd80e601c42134265804e014c01e407f80c601fa12ec265077a097246dc0ad010d0a1e1df83cf04c1001e0058007018d0a06140828689830fc424544a98952130246ac8d5074500ee080803b0eb5236602d82a491af007c46ac01b0639234e0598106915303a4142483d87ea20f201dc03b067a22a43afc0b50ebe234600c8106915300ec2b583030eaa1f3a415c3b9078a09823afc0b506391d76195832d0b851d56195856a80770cf42998449090e00ec3aa805d01ce0a94117882a8eab14cc3aa87c5065a159a3aac5330522159a3a8c7ed09be078201dc03b0ea204043af813d0e851d4601d847502021d443ae875f067e1d5435cc23d0745141605b818c895712dc41a403b8a660cf414f824f119e040445482a500ae016c35c8699004600ec2558505008d22a6117823b05ea22a43a148cf803e005c15244ad804a12b2466c0591081232e16082c7084d01d603a8029033e)) (q (ReplayFast.packedGroup 6 0x19e22eec0590bab0d4c42045d18c9e0dc432f45cf879210841b383bb06d6103411a823704c20b4c10345c78b1a16d611d82a48b4b1f0c1ff87d48b471d6c3e183430fa516760e581a88b370ee44b2458f877225122c1c7bf0d9209ac3db451f852e0a02226c42b089913ee3e287bb04d61b32277c3f5048a0a22151c243054513a6118823b04fd0b8616e82e10e29138645588d289bf0ab44cb44d7845e085a269c369089608441f98583084e0e3c46e890c871b0e3c1c681eb12f104e60c5817d02f204e443c449b87ea126a265c49502a9126e24b848888f3090c4b8444383ae125221fc0f5005e03e21ecc29912410b5e08e87ff071e135c1c6418b88860f640c582d7087e10241f582ab076216da231c1b50935111624b803a87b3110c222843f0ba1064e0d98751032508ce1198214821b04340a4418b831611e423183d888f310fc16b85e288c70e5c0c5430f881e1024187809305ed117e451868c8853074c3bd43d987b2153c2738429089d110e214818b072e0f6445b854e85af062c21481d311cd062e221818b088a173a0c5c45f0a9e139c23c84630316110c3f282d7066a171c2ea8429081e132a23cc18b08f2134c2b680bb08e9135e119813b0749134e23c818b087e0cf424b847488f3110c2d143eb8176125a0c5c443031615b41f585df0176110c20482ab076216d21f5c4630886176c0e9842907aa0faa0c5c45f0316153a22fc42908be118a226c3d5072a1132231c443087e177222dc4730175114e13f84018462085a1fec24105450fbe1f382a286630cc440a43d7855a0ccc47d43a7855a0e9a1d5c24307de0a8a0c5c4e703150e4641481bd08c50ae615c80c6869b1234298430588f20c92011c023008d094e05687f283c306ec3b941ad808225fc0a381ac83230ab4199851e8027004c0d981cf032204040f087f709c106460ea85a08027064400981890366094c0e387da84a7004c0d9819108b6070c269842d09f5004e2cd8013067a094c21585a484a706cc1a640138366116c27d842d09a6100c19e81cf03aa05342bd80bd09ae135426c87ed09de13a426784e70a1e137c0c381e1013603f41eb85a304a6114c18282df00260ca426d83ab075e090412182950801094e1c883fd07fe15342a081f104a6163a1ebc1cf0af6135c27781d5088a16742d182b106161f9c16783590b1e07c414583d704a513ee19e834d839e0534155857b017a135426c87ed069a133c273850f09be061c22781e1013608ac25382ad05be13ea1d6c1b507590b6e16d81868b4b07542d244d383aa169448785a2893710ac228853f075b134c24d83ad0325218606a899890ab0d9c4d4483b8892121a411c0170749166e15581d50b350afe41d87568263111c15f4111822204c2403c43f0a61163600c88708b07112c2c641d58b06075440347f789a615ea2c1c55909a606cc2c1457b836615ea3edc4910eed10be0f28202831710bc0c54309813a0c22390c0d70da11b8e16982d50622080a36cc3c504c51a3621688f68c130a4414986088d1308dc16a465583e20b521a3c303068d17a6225817e8b57099407944a9872a0e0a08cc16d1325042608484a90231167e158830b11f1163610882fa8b0707542bdc0bd10fd154e37886e3019a036436c88bf0d1106de0db85aa8a7b0d6c4b3835c8a6f0fbc2e54535814a0bda280c3970a0114b6049831e8a2f0ee44158263046a0a92288c3c7075111ee0a7817d00d214b20cbc47b032d0d7e1cb88ef06bd141e0e08803077e223a27ec033018d13ee29b83288997224c43088f8898f112421344c5892e121a25cc21108960fcc42a44a3802e00540c6879084b309640d7446f887e11ba24fc1b30bd1117e0de8460876f03e407a802f00a10ade17b82f5056e08521d9c75b0e02035435b43b183ae121a1d4c44905f10c9e1fa87f685570aac21781b3017a073c0a68326869b0d344d2438b806614421b2c0db0d190d8645288d2800702ec0018361060e0aec08081890f161cfc1b1c841016a006418f436183120aac32a842f0af6128c0a581bb098e226a1a6c86d08a1000e05d849706c2000c0608307085e15f4080834c86c3125c1b0890f0382160c155842f0b1a073c0a6872086c30edc2c640c183ae255205fc291065a141c1d44003860e0aac21781cf029a0d8c1b083b3076213542858197104602fc060800286c7053445a8450857f0fc41c54003855610bc0e7814d08a214fc29e84fb0a6a132c15f836306ca061c0018099097111761ee837c886b112417943b791ca167a1d4c32d0fb50d862178884869b0a4c1a688850a2d0c061b083ed04860eda0d5c02b008106160da81cf029a0ea20a0c1af0356053c0e54127819e1a5205dc4fd08b6124422e81cf09fa117421a81b507aa117c2a784cf09ce15243f68553093e05344d28193060207844788187030a050405d80ff011e049c26284bc9353110c435445d89fa10d41ea845d0a9e139c22783950ac615c40eb84c0934f02f40d989a4907300340078838934b073c43f4301885e0c024d1c029018d265600280868a232324063450186be1404200432790fe144426a83270a6f0ec429b4721817a1444390482d87e2111c1c645118a16144429b882d0766065a47ac2451329239621781f311ea23941af49a1852e267e1228260933b099407b499b8dde) (q (ReplayFast.packedGroup 6 0x124e26384928d1303cc34480f68d4b08f418e43a187420a9a09ec18b027a13441d145c58eee077c3a142d7882e0b5c15943db8aca10ac1ed45bd920217142de450380ca140a34cc005012d1a4e26383c109151a2622b809708fe2372342c0b7128107b642d821303da0b52341c0a9128107660ec8738844308842b7464580ae191233ac05b054d17b605580968bd717ac2f6466d80aa041a333c457092711542494663910e004221dc43b07ba213c2a644a1873e0364250466181a2034c341439f8d260e7a000c26f0001197e3e186b704a21ec227dc4fb04da09a4362465983be1dba32ac1f90021194646281490012084a323c1fb06f5191611a82a68c83058c3f8463d831621ba0bbc10b026e05da31cc00b000a052231bc117002118d61dd846a87d323241f44631887e031a317c6b30e66033c37e45f781f603d402a80208b93232421383e990ca031a1f2c3e907ca17222f7c29d053600822f5c32f066a17aa2f6c5ef065617b22e2c28d0b8917d620c81a6895b12b42fb82910be9173e05e85ce8b230cbc19b85908c2f062c0a781c112a518560a881228c1f05fc21a44e5884e0b3c0f88024884b0ccc14884248353035c34c415782ae030c0d4434989ca0d222fdc01d10e904f609d813d02f5081634482d283d307a4102417782ee054409545f183a61f6440a45cf88660cbc4314433865e10ca2bdc48d10160ee424243db848220241ed454382021c6228bc05b0541145611a82a089e308241f6833304860ab4278827089db108432a8024898f115c26344b1917207d2001c473000508e60588238871b0f141c643d9848a0f6223dc18b10d505de0c5817682fb062c0be4179831605e221cc3c50a2d10b60c5847a86bf10b41af4063885a239a000c09900c60b8c000892a855310e4154420b8382243a103c1c90396067c0bdc18b02f5012605882070471000625884ed0092000410540af815e214a280c019002e0e8a1a3c2930a860cac40c8515068d13de37880d50d49136e004800d018d12ce04e878a895b0a4c14685fa894f15ec3f5899084bf0f3c12f442f877211aa1d0c3a104c50d2e1a58542884b04041a5819087a7109416a43cb8812105c16a41278dbe049c38c43a1848a0a921cfc6850dba032c36a422d845a10ba117c057045e09e449782148703062c0c442398aaa062c49d421d88aa11640e3420785860b2c213404b85fa0a2c1ab403f87920eec1314025804a197c0258645014600fc48b40a3923e177a025c421081a197c051823512a20b4c012804b0196036431f865d120a195a025c04b0c59028e33880250cbe0d9c1b583bb00960f241308203043a081c15d891b0146129c32f836706d60eec02583c904c2080c116866505ba19da025c65f0842103402582d312a20064012884b0c7e0324319404b922a195c0c48657004a05b431f80cd0cb9009632f867b0c9208e4012804b00aa10542108369020e0394070833d06aa0d4c17b851b0c6a19641e4836707760dac1328261040e0aec1c08393872a183a1c0c6750c820a5431e4309872e17c2012c0250c610a5603283088473197c0128239074218ba11cc65f052a08e41b3836b04060f241dd826504c10a5632480550cf60d541cf8106850709e40bf422187a61402030c3c107920a12012c0250c9100d614a84ad09ed009601a865f004a01141e4836707760da41b5822102fe012c141821d046a08dc2e7884304c2018403382070576234419e86350ce20c2431c428387920d9c1dd836b0406098402e828306a22102141c42112a2103416983bb07920d9c1b5820307020982025c36706d6007400d8015016a2544025820284430f241e0804505120f2c1e48037082a1084211841b06d20db4206851b108602543f4864510910096022865f07820f241b4803f004a0a140bf4025806a0092025c421081a07f416980ad004100961e4865f007e0f04022828300961054210867704421914179863f004a093c332865f06ce0dac10182390ce20d9c1b482dd0c2a185c1c98678804b0094330866311621f7c4b140258cd6009425984db12c619c2110c65f0cee00fc02c836706d618dc11b8203049e18fc332866b004a12cc26d8221067a210231bc40d08420d9c1b582d3040e093c338863f0cca19ac4b187df0049012e01f836904ce05fc31b403f86ce0dac11a8646806b00d432486670ca20da432f83c107920114014803f050a05fc02586770cca0b8c31c404b8c6619dc3358639106a12f4258804a8ccf197c1e4842106ce0eec1b5840d0b9e254410182d304c218ee1a8895c8c6f1b34336826b0ccd18d631d863705ba0b7c31a46378cc60b8c31b465180de244a01ac6770cbe192401a83818cd204b61aa867a806b0f2402283c106d20a140bf86cd0c8a108420a836902fe0bcc034836707760db41b586710cca0b7430b880d006a080c00f82390cf20e0409686508d9b09b413786608d9302c411d831c8d1b0d9c1b486248cdf265401e4669815a258226bc36906d6135a32dc4a5095d196632c822b045219a232cc66f0ce9194e05b818d003e0c7a325c16d031113760b684dc8c87190c325464f8186031440643a186ce0da409e83a08c5718ac32c82510cb50e8611c83a08c8f095c101464585921912321c6470c8508ce1b4836b0465191611b89508c47194c32245df8c46) (ReplayFast.packedGroup 6 0x3fc1328688833305dc24681cb03161d9c1a9831301fe09944bf868882ef03fc45c803d000a212c132884102eb17b40794169869e22ea09bc695026304c435180cb0e4d04c6066880882130fc42238859031607b4098838f02ea22943fc40ff81fe042416484bf04b9042607f813710b21284084834f04b904de07f819902120d3c1888353091a1f943ef825d03fe257c14381c9029e075c0a080c3018a0acc37e816b0dba045a084c0ff02120662089c6ff01aa1ad2084c8b90b6a062c22b8805092e0f8412e8261046e07e4124831d0156054c3ed847f076d03fe0cc818b02b6115c1bc82c304260c4424680ff02260da41bf844707e220e4268816905f2058c0a881770ca20e341e883e306de07dc3b281090ec1044e07f8213091a06641bc82c3016224fc1a9831101020b24378818b0fbe1ae41d1854d073604dc1bb83bd077e07bc08988e910aa1e5c0f581f7836606f42c341eb8ace1dd4134876c8227059c0e4811703ae10fc00840ff83320de41618213016224fc246835306220b24378818b0576115c089837502da05bc0b188a507a60edc23f8427004a1c6c2fe81bd0db603fc31581f70c99044e18882c30316115c1b48447105a134423d837b02260f8c32881ea86eb0dd410983530de219641ff871a87a70204164818b08ae0ddc1bd83bf08fe1b3c401863086eb084c24683530de2188a109c37906ea084a1bdc2c906ce05a44b44213816222e446b89350d4a04c40cc82c90de2062c40284970426141432c86250e350dd60cc818b06f202c435282c902e60dec0b382c308ae0f4c23f837487a706640c5837901621a94164817306f605b445c884111ae24d409886f10efa18943b7873c86eb1824213417582ea05e41ba83d286f3186c1a987e50c3612341a983110332062c22b81c9029e075c260885b02d61ae41bc863708fa0f2c45287b703421a6231bc61b091a07241a981d710b60be41e381410d0a229441f437983ae0de432383bf02821b7406180c50c6d216e30d848d0392075c2608199029e0d4c378817b0a9a188e0e481d70df9186e311819911ae125c487861a8c47235c28288d70332062c311823d11aa07b422383f1071e1dfe095810b0e75188e24b876703320704234875f0de2062c22b8623090211fc1c586968c471d7c37886fc8c37141430a44bf869e1b220ccc199059602c448587f308ae12fc1a9848d03961b3c3e881890c4512fe0cc80b10fe622e43af861a826704cc1c644a190b607fc42b41998efe201442e843d091a25d41f088b9097e1d9c0e184a10b6a0b0411b885b03fe06644af86fc90bb201442e477f8efe0d4c246885d83961f923bfc75f0fca22e442086f1038612fc0eb83f9898223541fc876f0efe15b234cc1d701ee03d402880ab0d311d260a380508e8b0eec1e4825a8c2b18540bc46db8e8a1d2232ac3ff0db50ace407865505651f6e27687da8cc705140ab86628c2b18540ba47978e9a1e5c06c86ac90a706740e440798846108403c471981a21c62427c15302f11df63be87c4909302c44604687803e1a1a41fc48107ea0eda39dc15102f51b4e11e83a30d0f006c18d4661816e260c28241dd83ba1dea250c73b04b90e7e41f86d701961a1a1b2c4a1073e19841b286d29037206c024483988ae0da422384d11037059c3e8480d83be1b9a405c51b0795202606c86908d2b1d1c34a80d30e311a7e1fa88e111d91a5e34b83ff0d3d12fe05b84bf063920161a9875e89e306cc0de84f08cb3196439e4609853e19e433585d10c111ffe464819d09f9186e042890b0c23001402880f28c13182430d8609051a18420b4c0b1100a05a402447f780521c9603480c68e371c6c3ac46ed87361b6c1ff85fd037a1d1437680c90e491fc61e5848a8fd70e6c3f5879f8eb21e7c06b86fe8fd717f40de83ff0cb21d161ff87448fd3003c09547e58fca266c06c80d70d0d1f9636f88610d291da60eb80f88e371e7c06c86b48c270e5c1ca86128db71d6439a80c90dfd07ae42c81ea8137026c36d46e188ae02ac46f46978ed21b8434b80cf0e351f7e11882188fb7232c12e47d18162157a15ac0ab063a0ad41024779805224da1c4c8cb04b507ae22b882d026207ac1c4476f87fe07743bc4769907e1bfa3b1c94101f11bf63b481dd07f31bf439e422187f20882374c7070ed6060c3b2420385821c1410142b380220acc0f741db8ef2076c3b7462987fe1df2300c0ab128117f61ca83970c5113c62c2860109e217f20aec7630dd205743b747c58dfa1d322a6c23d1035084e2a6823d08b9048609088c704251bc61a784b08db71bc436d477d83ba1df23dbc1f1004a079c42e47a984760b5449c83a08eff1f041a187d08e7708ec1d04643850208c436241d98c8615ba0e2c1c50e7607740ec473b838a1cea3b4c7a907fe1e8a1a3c565068e15aa3b3c40d09d91c263bc870903061d9a3a8c1830ed10f4e20883d280f301e4406470586d620e237ec3ff0eb111761d1839b02761172362c3f5050a0a04125821686e309bc3bf409f928e112426083708137027c04d437182fe0bea0ccc45708fe0664213421386da109a0f5c1eb042507de1b8822503ed079611681e5113d189636286248de3027c04c87048dbb02dc36ac13503191b3e248847f01e9026e04d86ce83c70b8c0f146cd824605ea362c3970c11)))) (q (q (ReplayFast.packedGroup 6 0x58c0be81d70906038c09e84270c8217120bec001059200cc483817d01f20edc12c823682c702041e0800105860b2c22b825f09060b5c21381630fa1097e00082c9006611d4165825f120e03ec12c85a4810300cc00082c908ea121420c831303122294282887d010205bc00f88d70582098c1e78117101d0b06019817d05810c4e019848905af075c09e80330b8a05f6019847500020b24165817d04bf08f41bb839a827b0004019813c84b3015c0ed80510492098a0edc23b04bd04f616582588157076c3d94001800202ac01982d712ce04f418982570796121c3b386e1031608ec18e829702aa0a2c23a82fd03ae06240e184f10eed0b5e189803308ea0b5a189c001015604f401983130476259c28b851d12da25341e54313806611d4189814083db11d40a0c35d0281000600080b7006604f41b2831706a206240c6818b0d0e235c1ae829704ae009c16a877901e5000601983650b8a04f41a881ed00660d9418b8475027607240aa84db062a10042ab835d004e095c000431783ae0c5c3b441ed86ca16ac09e40018e021f5436587130fa61ee40f6800086cb00cc1a8847502b20b5a1a8c13d113a0c4c09e897f01e50c5e49e80268627228409e43118782232c0cc411382261d6216bc13b0b490b06150835c84270e5c2b74165847605920e2c1c90b8904f6019813d0d0e14143c8417d82b216920bcc4f70e9504f609e87e50066071409e8475016a056407180e1090e24f420c87df02f20624109878882f305e440e817c856b0564159c0330b4909be0ac80e90c85097e02b82a0827b04f401983b2849b075c0e1423786ba22e209ec033027a0f2c24380e3038b00cc0e2413d82b200cc11b82c1058e04f4126425988d6072209ec13d08ea072429d839b0b4904f60a7813d0b49093601981c303ae12241dc846b039508960eb82238762122420c8896842713ec2b341ef86a220aa0f6c22504461eba0f5c65f09f616e20edc26f0d8d071639b8701019e1ada0d1c1a308ae0fa209dc23d0da60e8c09d87e283330ee436c4177837615da0bac05d00b220aa098c1310eb505962fd831c828323542d2413384760a9a093c39f024d045639786f901921d3207fc141039101ce37c86ad019e1cba036c16510bd016e23d87d08067016c0588033118201b202dc11501fe016c019813300da01cc0bb4115806601cc09984c1092e1b4c330834f0df900ce08a84bf022a0d3c11d80ff00b601b41fa84570ece05d4258831d11ae09144ba83e1016e098c1e8803303f207fc0d081c3018e054c00586cc82eb04541a78496822b03fc03688050c02045405880690fe6063c21f817512aa031a0c7c3f501de075c142824d018d05d607f806d00b6045416480b904ba047e2b983db055a15aa08ac06d01fe0454122811e822b03fc1fa806d100a180422b8767023e0ef41258115073a10f40ba827b080203e422387fe82eb03fc036811f022a123446b8505100a0a0407783f8823f0fd413f828501de1304405848a822b03fc036849706260c44402805b0c02045413d8198822b092c1e783bd07ea25f414080ef0042122c2048419082e1b8c3408115023e05ea08ac1cb034e0712036c06d01fe016e13280710c76016c0f5407184ca0fd4142883d049a0102036c11500e202c4036823b069e0c5a036c071022a201405884570116021c052818b00da01ac07a84d108fe1b4c2ef823880e304540398071069e0c52039c48d062901c607f8115100a05d40558097001a01cc03881ed0cc2242418d8281047a1f14078862903b504564028115062612340c7893f01ea075c0e48136831f201407f8115069e1234189818f012e0034039807106ca07b61fa81cb0392062c0eb825909a20f3c229418f822a12340bac80501ea075c0e48364822b201407f83f508ae125c21e8115016224fc18e80f509d211fc1de83c9103611c208ac497087a201407f83f508ae04542588975048a0f8427682b50f520f4407a82c1033611fc03c4115892e10f415a8497087a13b446b880501fe0fd422b80f301ea013c23f81d702ea08f446a83a5121e0f740e1811505aa0b5c1be4175900a235c2828696822b0b04465881300f303cc0278079084e04541e8413386a60c5207fc175016203fc099818f06a6230404380a50c2105d60f6826502e907b607f8133031e0d4c0ba81eb909607ac01e417582ea02ac4a0813301fe063c24683530d3207243f2417582ea03fc0998353069e07bc0f680ef0cc21bf20f7c0ff0266063c425848d06a61b4c0bb84c083db05d407f8133031e212c2468353033303e40bbc8530fc905d607f8133031e12341a9869901e607240138364826703fc18a4109877e097a01bc249006d03fe07f8265021202c449f8133129205a601480690ed2031a099c109016224fc07f82650bba03ca084c0ff02d205dc188819903da05d4425801703de111c08481331122215c41687e9128507be0f681ef0a8205d40bb80ff03320d4c425848d02d222943f5413387be04cc2a241ef8a9a1f8a0bac19902ee1d9c2468353062603fc132816902ea1a24006800b0882250c46286ec83db05dc1a980ff04ca25fc02081eb800a05d20ccc1770ece123407f816908ae07240e5814f033207ac42981a103da09543f841ed88ae0ee41e2847d071107ae0bb848d0396062c3b383530626) (q (ReplayFast.packedGroup 6 0x137a0d5c415035506a606d81a88213146c084405b88b2016a0dbc1b70e8107563b180f6838b1a7437380cf0e3d06de0ef877483571034211842109c9067e168823510f5063e11582270f8105ce3fd87fc82c30ab412183388283105c167413d8032208a09dc30306bd04ce18383030b9904560db85b6821f1e6c3a383410f3903c608780f106820d0c3de410f8ea61d5c19f874c81e31efc1a287c681af1d6c3e583410fa5010639586f5019e1aa2016c265008225ac01682848197004c30240c78de61ca406786a68163189c0ea8602815f077439f409981f206740794095902211842a487d709c5020646080f480ff10f418f40798b1a212a039c265109603ea035c24511d9019e19687be8093012420881da80bf01ac0574053813201fa01fc059027500ce065862c8037006c325801b06c2014c00d803305621d9c01f830d003606240b085a50d1e19f447e4053803600cc158805312320e0416a4053803600cc1588767076600fe0638495098e05840c440338ca6006e3c884970066006c22a846700be00fc158830d092a112402982c9103620e4033405388ce11a422a82650ece125422482b105aa232c46680f70902075c01581c3035607e40a9403f8066233400d8073007e029402980f280e7017c233846908aa00cc466801b092a1124039889d004e0914476852f07ea0bbc174807880e7006c01988cd00be03cc049896f0101017e01988cd003608ec46c8675028208ec2968033003616aa01fc0b10cdd00ce019803f00be0aec16582c900e6197c33e867b10360bb4178813c80e7125c22a82c905960c340c7881b06d2019e22e85de80bf00fc01980b100be125c01f8067006602c402f4067806602c44b7803f031e177c033406f881a18d2033c455047100fe019801b047600fc4ab8133053e015c07982f100ce0bbc42180a50596206c1e183cd051100fe019806f0592066401f84970a96078c3c9406f806608ec4ad403f847611544ad82cb0592055401f818f103500ce3c8806f003600cc03980d7108225f4108809481af01cc00d806f0066035c15880c7092a199c24b844912660fd4297846902e603c413d807881af0a0417780f2812b140406b407380de025400d80330b7a01ca04ac06f003600cc12e81f9058e0ac43b3882b092a125c224848b03ae131c23482610492054c0e140338ece0c341588115033e00cc153801700ae03cc07b82ef012a031c24a849705aa115c0eb869f098e11a440981e7021e134c3f0419f853221040a0c14104f212540b9c449126603c4261414181e60bbc2778494822b045409341318dee1cb406786aa80df0d8c03741158476044e02e82a480df049c00dc01b0f21017e4b785a48037006c07080ef01d600bc02f830d092a115c22489330982122c01384c300de01441e082150a02136c0cf8049026101be02b85b480bf006c01780ef092a1124499858d00a1006e00d80e3016a031c02f89770fe60ac40b3849508921a4a02fc01b018e038c06f805f05620b5404f849480bf0d8c00dc01b01621fcc424818b02ce0ac402f80b10fe62124429830d02e6062c461814106d20d9c22e81d90cf20404346405f82261a4c24a401b803601bc3b38141106e0a04063806f0ece050408982b105aa017c03a84931195017e03787670282044c00d805f092a122c21c85bd022901be037818f88921252037c06f018e006c33381c500c223240c78494838b01bc33380ed033a125424b848108d2136c3ff836908420bec118821480df01bc089c2f101f101be03780c788ce125a037c01b01f2024c03782eb00da25bc06380290261006e00d87670282044c4a384948283125424b84570892120423384690ffd044e14f823b11b2006c07c82f10226102c208831109160502089c8cf00360ac414f81c5112208ec46c828b05aa07c4110811283d71164446401b8476006c2e3406d88b207aa00dc31f0b1a125424b801b0bf6119c23484ef041a0ba445e806d13020e82036c951129e01b426341eb833e193c21341e38ada0cbc2ba41db883e108c40d41c58882238a0bec0130b1105a601e8017024505660ac872e81af0d4c31d88cd01ae056403940d780e626141ff86fe819b05a406b86df019a1b5a06bc16901ae1c620b4c6ef0e8e032439341638d661ccc065875682b30ffc39a414188ce123a08ac1150e9904c608983ff0f8a045637c80d50d59020632a8114806701740fa40018066020400080b1026211d418a893d04de14f2098c033010224f40eb814100020b2428e840908ea04c411e86b908ba0712098c033010224f40eb814100020fd44838475056608ec364829702c603bc44e81590261058e419872501e505060408033127a11d4137413d8f861c4c3e987b90f6209a40f1413b924e236a040c0010162020401984750da6259c2d24081810200040138907027605a4079413b810200cc23a82b502762282040c03301020ee42448475027a038c0a0813b07c2150442982130e35050601981410476128c15041598faa21441094141806602041dc8489027a038c0f6413d806602041dc848903ae0004164813d07c209740ac8131839204c209ec0010066241c23a813d01e6076c0a0413d806611d40ac85a50d7200cc04083b9091203a40ac8001059211d43ef81eb0f1102060008081078200cc16582c308ae) (ReplayFast.packedGroup 6 0x37c485807c80b701142608911125a112424583c108ae0adc05a863b10820c7c49c807f0bee130c0ba809f00b607ac21d81210b7a0572064c08303120114224848b078e130423984c506aa0d4c08d80df121606bc033880102fe263c064411b889213141a983550312122c1e283b9098211cc29382b705ea1fec064c785017616ec14685c081070624022844909160f0422b8071091a244449680c908ce04a404180ef81be01f603e89868107130422482b70106252a064c92d008a24440c480c901be242c03e81bb0389032622484c1056e02d418f807f0107112424583c108ae0ac426182f70b9202d411885f680e3062404181c70ee5019e158860f05a10116022806700e203240bc8052808b0114064c067007601c2033c067033603242bc407d80b2009c08380a701f5019e038806700fa03bc01d80530a6210241d840ef80e201f40c480ef008a04043a180e3127a1d743c9407d80fa05cc0cd407d83360cf4077806700e2115c270807d03220f8408d81a10c9e0c9c3ae878c8237070c03ec07101de037c0cd833d09c2038c260875f00ce06ec0c88975032a1dd43b587070dce046c03e861f0862060c1c24191904a066a077c07101de00ec112805281df06240dd8071033604040c88739049a03ba0adc0f7004e056a0cdc0710ada1234022419180e2066c0eb81c30321066e19e81890336261c02c8107014e01ca0c8c33d0321066e48580ad0cda03ea0c8c4e103c104a6056855e80cf01c403381290ada014c246817983ae0ec42448409085d05ce08080dc825304040c4833d0e7e1d7c0b0878d0f160cfc3c2411b83121dc416f870681bb062439f40c983120cac3c64067808a040409480dd067a0a7c064811b00ce1862064c32b019205cc30540dd808a0cf4094829f01ba046c24b87c281bb03740224129808a0cf4038849b03ae071c080833d03761d1c270877281bb10dc0bc854e80e30374094807082bf033c37d412982be16b40af85d902be040409481730b7d05e627387dc82e70cac149834a8253057c19e84cb020204a20afc15f0b520cc42ae849d067a057c2f5810110cd057e197815e82c317ec4b041298ba60cac094415f820206ec2f8412985520bfc1a4411b85220a4c3034115853e1e62064c33d05220a7c3df4083837e0452035c56d00a601ac0eb848d127901c6029806b00e2032408d80830ae9046e4878519039a050c2ba40c980e215d40d880c882131f6423b40838172159c2b5808302c103262b085670106032206ac6eb0e7e035435040ef933a056a041c335066e170a038c06b00a615b4038818b0382053c16681ad0106141c236888f09d603bc071859b085a0a742e2837302f1020e2b6805300d601c42ba814f0382062c16681ad0c2e030c062815f0212255431e87e501de06942cd858f01060a6c1a788310bde004410b81290236045a084c05300d6057c0e0814f03160b340d6842d021206dc1b982be82bf038c4aa40718ada014c03580710aea04243e9415b81ea242c0934109866a15aa038c10900e215d41f3856b07fa15920aac0e5050904260aa8109033615d42b58335102d042608481558aea15ac19a879d037615820a1c0630add04261f9845906d211a41e8823f0aea0fbc2b5407187c20a5c4c6899f0a36099428f406b8ae6014c0a581d7098206f40a18570808b15cc2b6814b008a014c297841903ae167405c84c10396069c03583d510ee153c2a484e7103215c42b28991080623c2035c29700d601c4084414b8ae6025604a857481bb052c06e84910bae062419a879281bb052c2f981bb0312124406e414b892206f40ed40dd83961dda046c7df1062086a022c0dd011a014c2eb82ad03ae13041f285cb04860ccc02285e081bb15ac1ea842b07ae159a046c08d0bc6175c29b82a30b25023604685d903221652046c3a7011a170a064c243029620542f8855b0ab2132428483210806057c064847880a7014c2b1404780a616040298589035215b4023805302aa05cc06e4155835215b4029804702aa037619a82ad1052156428485290af9014e2b6804704ce06a4009847307ea12342448485039a10241a681d9017a06cc0a682ab134e165c26a84d909d6133c28781c3030e056c2b28241094e0c94157833b0a2612d425d8053124a03720ecc48d07ea1214204834d0912073405e82ad094e15920b9c3e1048a0a5c4c689a104ca05cc28f415588aa0f842a3898d134207c40fe802504ca147c47a83c703c9011e0d4856d008e077c24684750b0a00040aa81d90b5e1c5c2d941d98bfe17e40ec84a882ab123421e857b02aa105c0ee41df808e15fc2c4804707561602023c1a90ada004c0ef848d08ea078c1558599008e17320f1c2ab0b81077e246843d0af6055420b800103bb0b3c0ee835a837307243d041a9837215ca0bcc553035205e20dcc1b90ac502561ea8390811b06f404a4045841212a429085250a1213d427c832904e60b9c05c8045011a03ea0ecc1df0a4106460c881bd03c5061621583ad08c606140a681cf099a0b6a0a1c42b11e61182023c20907da0ab4199824303b2143428584f30a4613fc139827107060b9417383fb051e129418084af0286011a0f1c50f0aa222620eec357020a14520dcc1b903ba1fb44d341df8a1206420ecc33303b107762a4889883b7072c3d041d9817a))) (q (ReplayFast.packedGroup 6 0x1aec13486bc81bb09b41b840db817a173c21984050a1e25cc1da83af032d034617182dd0e2103361aa866881930a24322827e808f052c00e8617008d02fe035814a816f0cf403540b5816a03ca045c18b12f500be01789588043008404540498042012205ac02111bd02ae01087fe814700841c540a1804213f204fc021098d00ae010802a80ff008449d407180422252037c02107a1019e010842680c3062c0a78066807f07ec09140338456196a008c145002100960c3829508a10086012891f0cf200841b3836d1222048c0194025804a07c41e483bb06d20dac48f867900c200fc4108071017d018601083530cf500fe01f862d00c2106c0d5802112ee18fc069865d09ba195a030c671083606ac01080250c660af40668251025a19aa01fc41b0356008401f80b480430184010876701a219e401981250cad00ce01281f10ba20282010c06100661634440806f004208ec019809f0ad901be05b865680c300cc2b686490ce20d0433b4033806601bc051834f083606ac20a8421019202d2019c0ab00660d3c33d4033804a07c43a280ab06d20dac068835d01b6100411882150616018444e8033109201fa06dc67707920f04332827f0cd609a433c802503e21d1417e836706d217f430980db0c4207cc226861c81b70c2c000849081a30d9c1b4891c819b0d9c1b4860c819302fc29a84d6817f19dc1b48367073619e4338841508420bcc33282dd072502ae33d836906ce0e6c33c841b035602ac22d8490816b0da41b3839b083606ac01286710cf218cc15e80ab86ce0da431040a186ce15ba04fc6770cd60d0c324409b82d205ea019c649006618fa04cc1c90e9203fa048c2410609022e162893a8113043439d814881071ac40af873080ff245c324407d80360002038c7fb0429019e42381ae8023198c0628010803b062400e879080b70ac427282cf0bd20bd2022c7510e1500d63b9872301a61a82013c1d302f900760138045003a00d4485819500ce1254158835300b6020c17a4067804e125400e8067039a009c0d880fd0aea0f9c0844067806a242c00e8353032a094c1aa833d0576009c2ba81d30f4e1e8c394870f0f4a089c2814035804e00d424a405b8812103c17b4035803a062401a87730dd6034406d872312921a8201ac01d06aa0d4c01a804505b2062438587850dd61e2c2598835096e126201ac01d06aa039401a82670312019c1a987850e461bac3c586bf0142089c44140358312019c4c3801d008a039c0728027092211a4033821d020a0d4c1aa833d038600f44348043049206bc127825b0846200412a805b03121e343c287230f1e1afc114803480cf007401380e30aea0624214401d80ce01f41a78045003a01fc485807101e60bd4225822e80ff024400ec027092a01f40138045069e007403f890b12521fcc17a82b1061e020e24882cf121e0b34116407f80fa00744c087e4803b01f41a78045004e087403f890b12521fcc034807112460bd4158801d061e112c4188491059e0a0c10a8469013209dc27e407f80fe062406a407f930201f6033804506b20c2c03e81890aaa035203ec04506b20c2c2aa8091031202bc07680dd00fe020c02283590616155403e890f01360b64425813d0f3e196440682290955020e04180ae80f301e40554083833a070a03fc027092101f6390870c80f309a413686c280e3149c038403584da00d2033c0270929016e1c383f6804f016c033802708e601e40644027808a1124013852f010501e60228027089214bc0e3894700b601f448580ed019901b61ca83970bb5009e013805b00cf12340b9856c804f019c01384730191019e01380450892115c1588067087a01b448584c305ee1f4418482330cf101b6033843d091a0114158844908ae01b40eb82d3040a04a2036c067087a011422482b100b6122c0ad83c100d9019e02282b100b6112403e890b092e0c2c21a806706b20b44260820f033e03b412b8126804f016c0228449011212340138071013e022c0eb80ed03861f94014807900fd022e02d808a813f0114224802700e2062402d8988804f022402d80450892115c158843d013e242c17b88ff0fa203cc0138672813f022421e80450562016c2248767098e02440d1806d8892115c24583b90b9201b4238409183122622045c189015d02260e5818903c101fe22482b905ed01c604580890aaa024202dc0450892016c4a3852f01d2039c038848d013e01fc1b182f7081e02d203fc09f05620bdc00d839c80e301c4022805b128e039c0774071808a016c4a380e301ce03a4224852f00e2123403f836305ee103c04f80b5838611c204fc3e102c2166a03fc48d0312112422b82b1087a0bdc31d88cd00c201fa02dc05b0312027c0eb811b091a02d405f81c30ee502fe24f81b30bca02fc2f340b5823612344968045013e039c0eb844908ae0ac421e84c30e0a0bdc10a80b506d2157c094c2d5003610f44ba890f0405046e04f80e700b60114077c44908e601f4064409f8312011422484c1013e1234496811b032a0d8c07782b6824306cc0bb411b813e0114246844909160f041dc8457056210f4094839d00360c6204fc0450982016c239809f01930fac2d3409f889201f4485849706a6019a02dc05b03ae020e0c481c303c101fe094898680fb149c24b405b8312020c064848d00b6) (q (ReplayFast.packedGroup 6 0x21a44398097001a086c317813101060b742b54009801e0414246802503ae014401881af029e0072002c00f0206123401281d7002a006407d8057001200140188663010a059c0d74019920e242c2248060802b003c246802503ae13041aa80b901be038412989771292062c01f808d002224144018287023d004606e803a801f007403380c5091a075c0a7818b001e03e400883a90096027c2888093009a02944228015040e1b5408b401582d602ba008c1d7001e03e403380c30c020d644c08097120e02a406a400f80ce031424681d7098200940a7802f00a20d6400c8017002a14040248803028a004404583bf0a22003c18d4049891a0094033802f06b203ac062805103ae09942608457114a01ac224804901a901ae498856b0f1a1c2c171878080cf053c0eb848d035e0f1c0a3802510e6015c07b890704ca049a032c14f0271018e0c580e680bf110c05c81d7039a00740c585390aea15b42b2832f01210176203832280b7164402d85a0806702f425640238066008a02dc32d0b29015639486a701a61e52007c00f1115012e158809e808f1c5430087ce808b007400dc46f0382006c19e8053031611ac1dc854b02fa006c428804503a215bc22f804b0a55011623781c10ac5006e022846f0382201c4288055039a016c00d80470ad9006e02e801b01ad017605880630195016e4888161125a0e942d24055831611ac1dc88070a9615b4023891110f21e42023c0d702ca168a022c04508de0704023400b81c2002a023c0270f5501160c5846b0772122201cc40f00f500d619780da8017099401c800b003a011401a8136808b00e4005805501ca03a43948703015a060c391805d0e3900d60b68722801700e400581370c96264c005c0e90016039401c80350016242c0b680ae801700d40228039001604d4459400b808a00d403f89930072015405685d5020e007419e818b02ce011c0058413083a0bda005c0ad00aa175417a807b00ce112c005827d04f60444037846901fd002e056807b00ce112c17a805b11b600340058903042900d601a8039008a04d402f8171003a05bc457404580fe00e400e808100aa02b4022888901ca01ac032808711a6033419e835300a601e416c809d011e23ac25e818f103d021e01a80458072020400e816d01ca01143bd40818072007408c813680ff00e435b80d30f4200740b6879080f7105c158807e80f31ac4069879a80d71a2c069870c807300e4093805501ca01ac07480c70306261c059805d0d36033c3724047803a011c444805280d71b44067868a808f0074029804712aa01ac04c40398dae00e4348405d915a1fd201cc07b0072261c01c807b024e033c02e88d301661cdc1aa807880bb00e409380b300ba01e64758158807f1124293400f801e00fa038c2b105ee0bec18682148023055c008405781f603d402a8050809f0cf4133832d022901361e38481100500ee0008566805b1254283401f8f9e0b843dd400380f2160a000c01d03160094000803b07ea00b41d484490a66251c22b800301c6028c00383dd08d212e4080400380760fd4016801f004a0004299848d0892251c22b801d009a01f400180f1024e17ec0b3807100fd000e01280010a6612341fa8449128e00ec22b80c9102601c4001404d88e204dc1de80c8803f00940008533091a15b2000c025000211d4246803b068e15b2000c0010076009407e848d0ada007c1de824b009a03c44968911042e1b1409783a310f225f407280e90e12041c4998293015a102420b858b10f60c0c1008613016d01361de8025091a15b4000803b07ea115c0b085fb04ea07540eb847f009a119c05580b4809b11c405f810e803f009401d80fd091a15b400083f508ae02840848933081203b402783bf08d20f74068804d02c217ec08781d50242015c153801f115a18544838080809b0a14078804d01ca24444698107025e02b437486150241013e050856d00de11c4088804f125a24440b0815508ba0ddc43c87090526184c3c7404f8ada03c42fd81d500ae013c15388ad010e18f400e40878c72070c04380888213075c1fa84570212009401d80fd091a032423f856d005a00740c580a30eaa058a084c025007603f424683f5019200b423483dd02030e6c036871a81fb000401283f5090a1224204846b077a01ac19e80c901ad000e001856881a314bc0eb85f48193058445440b78f9a1ed4068856a8143146c064403b804a0fd41f08457048a01bc05b8449088e102400080fd007604cc23883d90202042431c88690142020c26e878a8213082c00e4101800201b41cd87c8807703b40f881ff007503f6204834d0ad902de49981cd004a147424683f505f2115c1f0824500de04fc05b40bf8316048205bc56d0ac604040c9403b8ad604ec2b74025807602fc012403b839e02da012c03b057602dc0128572807702dc2b980fd039a11cc084803b0a6601aa084c49707d60cf401240fd88e6251c49e83eb030a1732079c1cf004b05340da83d5085606141d68827099a14fc2278399004903be0c5815300cd02de05b80bf867a111205bc0b7017e03bc2c283d508560e54227884d10ed02fe05b847308ea125c1f580bf0b3e16c2077c0b70b6d01a603480a0816f0fd40eb893d075202dc24b40ed88120502073c16700cd037606e86c10f0e09ac3c140dd81ba) (ReplayFast.packedGroup 5 0x18009012a000400681d70015000e00380048003075c001883b067a121c0008052801b075c000c011001e000c00684470892089424480b9002a22944568683076e08640008949002607bc00f40158022000c0078793002700341998566802315b40068303002211240eb800704460ab419580b9008e19fc3d6818100b900462158008801f000c49e400d889215aa000c001023d002e00084c4801300042b9400780020032002c009000300740008617000e007400081c1000a017a003c007003a0004002802c800f00740608001803a001422a8007125a0054007800b01c603a40128449008a1204009801100020f84143825d04c200dc12380ef02a60ac40f4898b108900460038005004a0d8400784491222007422a812b0efe042c0a880ad0072018c0454001800e0094002800b06c2000407180150f0a00cc391400b800a002c000856d0aea158c01380348017004400580068023003c00c80111076005a008c01101f6136c00d4019802203ec26d8019003700440078005000e24b424a844909820adc03883628033001400383610f25004600e80110035005e002805a802300440028007001e125448884490ada24b4053821f08aa007406f80170072018c02a401780420102009c0590031003e0078005002615b2007c005001e007200ac005000e24b400e8113001f000400a4007803a001400a8005001e01f40078023000a15b4003800101e2233c4178017031a0352010c32d0075005e0008005105e0a7c00e801b08d2062c22a8167002e066423e8020801f00740c582cd001d004e2b584250acd003e0028023001e000414f856d005200ec2de832d0e9e1abc06c804e801f001424a87a108ca003c009402989b600743fb80291096229442740238056150c011402b817a158a012c005002a0072011c0050ad9006622a8043007a0f84015401788aa01a2003c007003a00144bf89810052212c03a89a30fee03c400b80770a0a16343f3809a802b125400d401383661622008c1cf0ac5001600e801b000a000c2ba4005800a243c0074005803a11a431e80050ac5003e0e98142801b12440018496801307dc0dc40058026000e00184730176123419e80f30ae5000e2b1801d03ae003c00480e1000a053c06280df00ca0684082807309820414081848d004a0d4c1aa800d002222b401d800304321124453400386aa000a008c17b002a1fbc00840158f1e1c2c35f878b00461a82006c00d02f604741cd806d0f1d00360b5887d022d0026002800f020a040c246802503ae13041a9800901f6007444480ff078e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14775 : (runProg 6 (evenMask 217) (s14775,get4 s14775 0) p14775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h27 h32 h46 h56 h60 h64 h78 h86 h87 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u2 := (R (R (R (R Z4121 u22 22) u23 23) u86 86) u87 87)
  have u66 := (R (R (R (R Z4122 u22 22) u23 23) u86 86) u87 87)
  have u3 := (R (R (R (R Z4123 u22 22) u23 23) u86 86) u87 87)
  have u67 := (R (R (R (R Z4124 u22 22) u23 23) u86 86) u87 87)
  have u14 := (R (R (R (R (R Z4751 u22 22) u23 23) u78 78) u86 86) u87 87)
  have u79 := (R (R (R (R (R Z4904 u15 15) u22 22) u23 23) u86 86) u87 87)
  have u45 := (R (R (R (R (R Z5065 u22 22) u23 23) u86 86) u87 87) u109 109)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s14775 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z1760 u66 66),(R (R u56 Z2880 56) u64 64),Z5557⟩,⟨Z476,(R Z2025 u111 111),Z3246,Z6732⟩,⟨(R u32 (R u14 Z774 14) 32),(R u60 Z2245 60),Z3722,(R (R (R Z7169 u46 46) u64 64) u110 110)⟩,⟨(R u27 Z1353 27),Z2623,(R (R Z5106 u22 22) u86 86),(R (R (R Z7714 u28 28) u46 46) u110 110)⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R u4 Z1825 4),(R u121 Z2942 121),Z5774⟩,⟨(R u4 Z561 4),(R Z2079 u120 120),Z3341,(R (R (R Z6835 u28 28) u46 46) u110 110)⟩,⟨(R (R Z911 u66 66) u86 86),(R (R (R u45 Z2316 45) u46 46) u61 61),Z3786,(R Z7347 u28 28)⟩,⟨Z1481,(R Z2716 u124 124),(R (R Z5177 u22 22) u86 86),(R (R (R Z7765 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R u53 (R u45 Z1879 45) 53),(R u121 Z2980 121),Z6286⟩,⟨(R u45 Z619 45),Z2164,Z3488,(R (R Z6989 u28 28) u111 111)⟩,⟨(R u53 Z1041 53),Z2461,Z3860,(R (R Z7441 u28 28) u111 111)⟩,⟨Z1533,(R u117 Z2742 117),(R (R Z5258 u23 23) u87 87),(R (R Z7838 u46 46) u110 110)⟩⟩,⟨⟨Z387,(R Z1974 u110 110),(R (R (R Z3181 u46 46) u61 61) u64 64),Z6630⟩,⟨(R u79 Z733 79),Z2198,Z3615,Z7080⟩,⟨Z1315,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5057 u22 22) u23 23) u86 86) u87 87),(R Z7512 u28 28)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u117 Z2787 117),(R (R Z5305 u23 23) u87 87),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1782,(R u121 Z2930 121),Z5657⟩,⟨(R (R Z491 u66 66) u78 78),(R Z2029 u111 111),(R Z3261 u111 111),(R Z6747 u64 64)⟩,⟨(R u1 Z814 1),Z2264,Z3735,(R Z7242 u28 28)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z2658,(R (R Z5114 u22 22) u86 86),(R (R Z7722 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R u4 Z1837 4),Z2946,Z5855⟩,⟨(R u68 Z580 68),(R u57 Z2086 57),Z3359,(R Z6853 u111 111)⟩,⟨Z947,(R (R u45 Z2321 45) u61 61),Z3823,(R (R Z7366 u46 46) u110 110)⟩,⟨Z1496,(R u53 Z2722 53),(R (R Z5199 u23 23) u87 87),(R (R Z7792 u46 46) u110 110)⟩⟩,⟨⟨(R (R (R Z303 u3 3) u8 8) u15 15),(R u117 Z1907 117),(R u121 Z3037 121),(R (R Z6334 u46 46) u110 110)⟩,⟨(R u14 Z653 14),Z2177,Z3566,(R (R (R Z7031 u46 46) u110 110) u111 111)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z2477 u46 46) u64 64),Z3873,Z7451⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R u117 Z2747 117),(R (R Z5263 u23 23) u87 87),(R (R Z7844 u46 46) u110 110)⟩⟩,⟨⟨(R u65 Z418 65),Z1982,Z3199,Z6654⟩,⟨(R u79 Z739 79),Z2217,Z3641,(R Z7122 u28 28)⟩,⟨Z1322,(R u121 (R u117 Z2544 117) 121),(R (R (R (R Z5063 u22 22) u23 23) u86 86) u87 87),(R (R (R Z7584 u28 28) u46 46) u110 110)⟩,⟨(R u65 Z1694 65),(R u56 (R u53 Z2809 53) 56),Z5333,(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z1808,(R u121 Z2934 121),Z5687⟩,⟨Z523,(R u56 Z2038 56),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z6775 u46 46) u110 110)⟩,⟨(R u65 Z849 65),Z2279,Z3741,Z7285⟩,⟨Z1447,Z2666,(R (R Z5141 u22 22) u86 86),(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R u65 Z213 65),(R u68 Z1853 68),(R u60 (R u57 Z2950 57) 60),(R (R Z6086 u46 46) u110 110)⟩,⟨(R u68 Z587 68),(R u121 Z2112 121),Z3386,(R (R Z6874 u46 46) u110 110)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z2407,Z3830,(R (R Z7388 u46 46) u110 110)⟩,⟨Z1500,(R u53 Z2731 53),(R (R Z5225 u23 23) u87 87),(R (R (R Z7814 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R (R Z330 u67 67) u87 87),Z1937,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z6434 u46 46) u110 110)⟩,⟨(R u14 Z658 14),(R Z2184 u110 110),Z3589,(R (R Z7049 u46 46) u110 110)⟩,⟨(R u121 Z1270 121),Z2498,Z3878,(R Z7478 u64 64)⟩,⟨(R u32 Z1557 32),(R u117 Z2752 117),(R (R Z5275 u23 23) u87 87),(R (R (R Z7849 u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z427 65),Z1998,(R Z3209 u110 110),(R (R Z6674 u46 46) u110 110)⟩,⟨(R u79 Z748 79),Z2225,Z3683,(R Z7136 u64 64)⟩,⟨Z1330,Z2576,(R (R (R (R Z5068 u22 22) u23 23) u86 86) u87 87),(R Z7692 u28 28)⟩,⟨Z1712,(R u117 Z2843 117),Z5403,Z1712⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z1816 u67 67),(R u121 Z2938 121),Z5723⟩,⟨(R u4 Z548 4),Z2060,Z3319,(R Z6792 u64 64)⟩,⟨(R (R Z888 u2 2) u20 20),(R Z2291 u124 124),Z3762,(R (R Z7303 u46 46) u110 110)⟩,⟨Z1474,(R u60 (R u56 Z2683 56) 60),(R (R Z5152 u22 22) u86 86),(R Z7756 u111 111)⟩⟩,⟨⟨Z228,(R u68 Z1860 68),(R u57 Z2956 57),(R (R Z6218 u46 46) u110 110)⟩,⟨Z599,(R u121 Z2125 121),Z3424,(R Z6945 u64 64)⟩,⟨(R u68 Z1010 68),Z2418,Z3840,(R Z7434 u28 28)⟩,⟨(R u14 Z1510 14),(R u117 Z2737 117),(R (R Z5247 u23 23) u87 87),(R (R (R Z7829 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R u68 Z371 68),Z1969,(R u121 (R u117 Z3149 117) 121),Z6538⟩,⟨(R u14 Z666 14),Z2189,Z3595,(R Z7067 u64 64)⟩,⟨(R Z1282 u91 91),(R (R Z2502 u110 110) u111 111),Z3882,(R (R Z7484 u46 46) u110 110)⟩,⟨(R u32 (R u24 Z1608 24) 32),(R u53 Z2758 53),(R (R Z5284 u23 23) u87 87),(R u32 (R u24 Z1608 24) 32)⟩⟩,⟨⟨Z436,Z2010,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z6694 u46 46) u110 110)⟩,⟨(R (R u79 Z756 79) u111 111),(R Z2240 u111 111),Z3696,(R (R Z7159 u46 46) u110 110)⟩,⟨Z1337,Z2608,(R (R Z5079 u22 22) u86 86),(R Z7699 u28 28)⟩,⟨Z1743,(R u56 (R u24 Z2866 24) 56),Z5532,Z1743⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z1761 u66 66),(R u57 Z2917 57),Z5566⟩,⟨Z482,Z2026,Z3255,Z6733⟩,⟨(R u79 Z791 79),(R u60 Z2248 60),Z3725,(R (R Z7184 u46 46) u110 110)⟩,⟨(R u27 Z1358 27),(R Z2634 u59 59),(R (R Z5108 u22 22) u86 86),(R (R Z7715 u28 28) u111 111)⟩⟩,⟨⟨(R u1 Z176 1),(R u4 Z1828 4),(R u121 Z2943 121),Z5802⟩,⟨(R u4 Z564 4),(R Z2080 u120 120),Z3351,(R (R Z6844 u46 46) u110 110)⟩,⟨(R (R Z913 u66 66) u86 86),(R (R (R u45 Z2318 45) u46 46) u61 61),Z3789,(R (R (R Z7349 u28 28) u46 46) u110 110)⟩,⟨Z1485,(R (R Z2717 u120 120) u124 124),(R (R Z5182 u22 22) u86 86),(R (R Z7783 u46 46) u110 110)⟩⟩,⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R u53 (R u45 Z1885 45) 53),(R u121 Z2981 121),Z6294⟩,⟨(R u79 Z637 79),Z2166,Z3498,(R (R Z7018 u46 46) u110 110)⟩,⟨(R u53 Z1043 53),Z2463,Z3861,(R (R Z7443 u28 28) u64 64)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R u117 Z2743 117),(R (R Z5259 u23 23) u87 87),(R (R (R Z7839 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1975 u110 110),(R (R (R Z3182 u46 46) u61 61) u64 64),Z6634⟩,⟨(R u79 Z734 79),Z2207,Z3619,(R Z7081 u64 64)⟩,⟨Z1317,(R u57 (R u53 Z2524 53) 57),(R (R (R (R Z5059 u22 22) u23 23) u86 86) u87 87),(R Z7516 u28 28)⟩,⟨(R u1 Z1663 1),(R (R Z2805 u86 86) u120 120),(R (R Z5312 u23 23) u87 87),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1787 u3 3),(R u121 Z2931 121),Z5661⟩,⟨(R (R Z492 u66 66) u78 78),Z2030,(R Z3263 u111 111),(R (R Z6760 u46 46) u110 110)⟩,⟨(R u65 Z840 65),Z2269,Z3737,(R (R (R Z7244 u28 28) u46 46) u110 110)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z2660,(R (R Z5129 u22 22) u86 86),(R (R (R Z7723 u28 28) u46 46) u110 110)⟩⟩,⟨⟨(R u65 Z207 65),(R u4 Z1838 4),(R u60 (R u57 Z2947 57) 60),Z5990⟩,⟨(R u68 Z581 68),(R u57 (R u45 Z2089 45) 57),Z3372,(R (R Z6865 u46 46) u110 110)⟩,⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R u45 Z2402 45),Z3826,(R Z7367 u111 111)⟩,⟨Z1497,(R u53 Z2724 53),(R (R Z5206 u23 23) u87 87),(R (R (R Z7793 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R (R (R (R Z306 u3 3) u8 8) u15 15) u23 23),(R u117 Z1909 117),(R u121 Z3039 121),Z6342⟩,⟨(R u14 Z654 14),Z2178,Z3572,(R (R (R Z7033 u46 46) u64 64) u110 110)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2478 u46 46) u64 64),Z3874,(R Z7452 u64 64)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R u117 Z2748 117),(R (R Z5266 u23 23) u87 87),(R (R (R Z7845 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R u65 Z421 65),Z1984,(R Z3205 u110 110),(R (R Z6658 u46 46) u110 110)⟩,⟨(R u79 Z742 79),Z2219,Z3644,(R (R (R Z7124 u28 28) u46 46) u110 110)⟩,⟨Z1325,(R u121 (R u117 Z2550 117) 121),(R (R (R (R Z5064 u22 22) u23 23) u86 86) u87 87),(R Z7688 u28 28)⟩,⟨(R u65 Z1698 65),(R u53 Z2817 53),Z5383,(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u20 20),(R Z1813 u67 67),(R u121 Z2935 121),Z5693⟩,⟨(R u79 Z526 79),(R u56 Z2044 56),(R (R Z3313 u96 96) u124 124),Z6783⟩,⟨(R u65 Z851 65),Z2281,Z3753,(R (R (R Z7289 u46 46) u64 64) u110 110)⟩,⟨(R Z1469 u61 61),(R u60 Z2668 60),(R (R Z5146 u22 22) u86 86),(R (R (R Z7731 u28 28) u64 64) u111 111)⟩⟩,⟨⟨(R u65 Z218 65),(R u68 Z1854 68),(R u57 Z2951 57),(R (R Z6154 u46 46) u110 110)⟩,⟨(R u68 Z589 68),(R u121 Z2117 121),Z3390,(R (R (R Z6878 u46 46) u110 110) u111 111)⟩,⟨(R u68 Z999 68),(R u45 Z2412 45),Z3833,(R (R (R Z7392 u46 46) u110 110) u111 111)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R u53 Z2732 53),(R (R Z5226 u23 23) u87 87),(R (R Z7819 u46 46) u110 110)⟩⟩,⟨⟨(R u68 Z361 68),(R Z1945 u46 46),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z6494 u28 28)⟩,⟨(R u14 Z660 14),(R Z2185 u110 110),Z3591,Z7053⟩,⟨(R u121 Z1271 121),Z2499,Z3879,(R (R Z7479 u46 46) u110 110)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R u56 (R u53 Z2754 53) 56),(R (R Z5276 u23 23) u87 87),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z428 65),Z2003,Z3211,(R Z6678 u111 111)⟩,⟨(R (R u79 Z753 79) u111 111),(R Z2236 u111 111),Z3684,(R (R Z7141 u46 46) u110 110)⟩,⟨Z1331,Z2581,(R (R (R (R Z5071 u22 22) u23 23) u86 86) u87 87),(R (R (R Z7693 u28 28) u46 46) u110 110)⟩,⟨Z1729,(R u117 Z2844 117),Z5417,Z1729⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z1817 u67 67),(R u121 Z2939 121),Z5732⟩,⟨(R u4 Z551 4),Z2061,Z3331,(R (R Z6814 u46 46) u110 110)⟩,⟨Z892,(R Z2292 u124 124),Z3763,Z7305⟩,⟨Z1475,(R (R Z2713 u120 120) u124 124),(R (R Z5156 u22 22) u86 86),(R (R Z7759 u46 46) u110 110)⟩⟩,⟨⟨(R (R (R Z251 u2 2) u8 8) u22 22),(R u68 Z1862 68),(R u121 Z2977 121),(R Z6222 u111 111)⟩,⟨(R u14 Z605 14),Z2136,Z3425,(R Z6985 u28 28)⟩,⟨(R u68 Z1012 68),(R Z2426 u15 15),Z3854,(R Z7435 u28 28)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R u117 Z2738 117),(R (R Z5248 u23 23) u87 87),(R (R Z7831 u64 64) u111 111)⟩⟩,⟨⟨(R u68 Z373 68),(R Z1971 u110 110),Z3158,Z6546⟩,⟨(R u14 Z669 14),Z2193,Z3596,(R Z7071 u28 28)⟩,⟨Z1288,(R (R Z2503 u110 110) u111 111),Z3883,(R (R (R Z7485 u46 46) u64 64) u110 110)⟩,⟨(R u32 Z1609 32),(R u53 Z2761 53),(R (R Z5298 u23 23) u87 87),(R u32 Z1609 32)⟩⟩,⟨⟨Z440,Z2016,(R (R Z3235 u61 61) u64 64),(R (R (R Z6698 u46 46) u64 64) u110 110)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z2241 u111 111),Z3708,(R (R Z7163 u46 46) u110 110)⟩,⟨Z1338,Z2610,(R (R Z5081 u22 22) u86 86),(R (R (R Z7701 u28 28) u46 46) u110 110)⟩,⟨Z1746,(R u56 Z2871 56),Z5535,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1762 u66 66),(R u57 Z2928 57),Z5571⟩,⟨(R (R Z487 u66 66) u78 78),(R Z2027 u111 111),(R Z3258 u111 111),Z6738⟩,⟨(R u79 Z793 79),(R u60 Z2250 60),Z3729,(R Z7191 u28 28)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2635 u59 59),(R (R Z5110 u22 22) u86 86),(R (R (R Z7719 u28 28) u46 46) u110 110)⟩⟩,⟨⟨(R u1 Z186 1),(R u4 Z1834 4),(R u121 Z2944 121),Z5838⟩,⟨(R u68 Z574 68),(R Z2081 u120 120),Z3353,(R Z6847 u64 64)⟩,⟨(R Z914 u66 66),(R (R (R u45 Z2319 45) u46 46) u61 61),Z3791,Z7356⟩,⟨Z1487,(R (R Z2718 u120 120) u124 124),(R (R Z5192 u22 22) u86 86),(R (R Z7787 u46 46) u110 110)⟩⟩,⟨⟨Z281,(R u117 Z1900 117),(R u121 Z2982 121),(R Z6306 u28 28)⟩,⟨(R u79 Z639 79),Z2171,Z3503,(R Z7021 u64 64)⟩,⟨(R u117 Z1067 117),Z2472,Z3866,Z7447⟩,⟨(R (R Z1548 u86 86) u96 96),(R u117 Z2744 117),(R (R Z5261 u23 23) u87 87),(R (R Z7841 u64 64) u111 111)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1976 u110 110),(R (R Z3183 u46 46) u61 61),(R (R Z6638 u46 46) u110 110)⟩,⟨(R u79 Z736 79),(R Z2210 u59 59),Z3620,(R (R Z7103 u46 46) u110 110)⟩,⟨Z1319,(R u57 (R u53 Z2525 53) 57),(R (R (R (R Z5061 u22 22) u23 23) u86 86) u87 87),(R Z7578 u28 28)⟩,⟨(R u65 Z1689 65),(R u56 (R u53 Z2807 53) 56),Z5329,(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1802,(R u121 Z2932 121),Z5666⟩,⟨Z493,(R u56 Z2033 56),Z3293,Z6764⟩,⟨(R u65 Z843 65),Z2270,Z3738,(R (R Z7253 u46 46) u110 110)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z2661,(R (R Z5131 u22 22) u86 86),(R (R (R (R Z7727 u28 28) u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z208 65),(R u68 Z1848 68),(R u60 (R u57 Z2948 57) 60),(R (R Z6014 u46 46) u110 110)⟩,⟨(R u68 Z583 68),(R u57 (R u45 Z2095 45) 57),Z3382,(R (R Z6870 u46 46) u110 110)⟩,⟨(R (R Z967 u67 67) u91 91),(R u45 Z2403 45),Z3827,(R (R Z7379 u46 46) u110 110)⟩,⟨Z1498,(R u53 Z2725 53),(R (R Z5207 u23 23) u87 87),(R (R Z7795 u64 64) u111 111)⟩⟩,⟨⟨(R u79 Z316 79),(R u117 Z1913 117),(R (R u60 (R Z3073 u59 59) 60) u64 64),Z6362⟩,⟨(R u14 Z655 14),Z2182,Z3574,(R (R Z7035 u64 64) u111 111)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2480 u46 46) u64 64),Z3875,(R (R Z7475 u46 46) u110 110)⟩,⟨Z1553,(R u117 Z2749 117),(R (R Z5268 u23 23) u87 87),(R Z7846 u111 111)⟩⟩,⟨⟨(R u65 Z422 65),Z1986,Z3206,(R Z6662 u111 111)⟩,⟨(R u79 Z743 79),Z2223,Z3647,Z7131⟩,⟨Z1326,(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z5066 u22 22) u23 23) u86 86) u87 87),(R Z7690 u28 28)⟩,⟨(R u65 Z1700 65),(R u53 Z2818 53),Z5389,(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z1814 u67 67),(R u121 Z2936 121),Z5719⟩,⟨(R u79 Z532 79),(R Z2052 u8 8),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z6789 u46 46) u110 110)⟩,⟨(R u65 Z854 65),(R Z2289 u124 124),Z3758,(R (R Z7291 u64 64) u111 111)⟩,⟨(R Z1470 u61 61),(R u60 (R u56 Z2671 56) 60),(R (R Z5147 u22 22) u86 86),(R (R Z7737 u46 46) u110 110)⟩⟩,⟨⟨(R u65 Z219 65),(R u68 Z1857 68),(R u57 Z2952 57),Z6206⟩,⟨(R u68 Z590 68),(R u121 Z2119 121),Z3415,(R (R Z6879 u46 46) u110 110)⟩,⟨(R u68 Z1004 68),(R u45 Z2413 45),Z3835,(R (R Z7393 u46 46) u110 110)⟩,⟨(R u32 Z1504 32),(R u53 Z2735 53),(R (R Z5229 u23 23) u87 87),Z7825⟩⟩,⟨⟨(R u68 Z365 68),Z1957,(R u121 (R u117 Z3136 117) 121),(R (R (R Z6517 u28 28) u46 46) u110 110)⟩,⟨(R u14 Z663 14),(R Z2187 u110 110),Z3593,Z7058⟩,⟨(R u121 Z1279 121),Z2500,Z3880,(R Z7482 u64 64)⟩,⟨(R u27 Z1566 27),(R u56 (R u53 Z2755 53) 56),(R (R Z5279 u23 23) u87 87),(R (R (R Z7851 u46 46) u64 64) u110 110)⟩⟩,⟨⟨(R u65 Z430 65),Z2007,(R (R (R Z3232 u59 59) u61 61) u64 64),Z6682⟩,⟨(R (R u79 Z754 79) u111 111),(R Z2237 u111 111),Z3686,(R Z7142 u111 111)⟩,⟨Z1335,Z2602,(R (R (R (R Z5072 u22 22) u23 23) u86 86) u87 87),(R (R Z7694 u28 28) u111 111)⟩,⟨(R Z1734 u2 2),(R u117 Z2846 117),Z5521,(R Z1734 u2 2)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z1818,(R u121 Z2940 121),Z5738⟩,⟨(R u4 Z555 4),Z2065,Z3337,(R Z6829 u28 28)⟩,⟨Z899,(R Z2293 u124 124),Z3776,(R (R Z7328 u46 46) u110 110)⟩,⟨Z1476,(R (R Z2714 u120 120) u124 124),(R (R Z5164 u22 22) u86 86),(R (R (R Z7763 u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R u68 Z1864 68),(R u121 Z2978 121),Z6226⟩,⟨(R u45 (R u14 Z609 14) 45),Z2151,Z3427,(R Z6986 u28 28)⟩,⟨(R u68 Z1016 68),Z2454,Z3858,(R Z7438 u28 28)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R u117 Z2740 117),(R (R Z5251 u23 23) u87 87),(R (R Z7833 u46 46) u110 110)⟩⟩,⟨⟨(R u68 Z378 68),(R Z1972 u110 110),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6554 u46 46) u110 110)⟩,⟨(R (R u14 Z675 14) u46 46),Z2194,Z3613,Z7072⟩,⟨Z1305,(R (R Z2504 u110 110) u111 111),Z3885,(R (R Z7487 u64 64) u111 111)⟩,⟨(R u32 (R u24 Z1614 24) 32),(R u117 Z2784 117),(R (R Z5301 u23 23) u87 87),(R u32 (R u24 Z1614 24) 32)⟩⟩,⟨⟨(R u14 Z459 14),Z2022,Z3242,(R (R (R Z6700 u46 46) u64 64) u110 110)⟩,⟨Z758,Z2242,Z3710,(R (R (R Z7167 u46 46) u110 110) u111 111)⟩,⟨Z1339,Z2611,(R (R Z5103 u22 22) u86 86),(R Z7703 u28 28)⟩,⟨Z1749,(R u56 (R u24 Z2872 24) 56),Z5540,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1763 u66 66),(R (R (R u57 Z2929 57) u59 59) u61 61),Z5654⟩,⟨(R (R Z488 u66 66) u78 78),(R Z2028 u111 111),(R Z3260 u111 111),(R (R Z6744 u46 46) u110 110)⟩,⟨(R (R Z810 u78 78) u96 96),(R u60 Z2254 60),Z3733,(R Z7238 u28 28)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2645,(R (R Z5113 u22 22) u86 86),(R (R Z7720 u28 28) u111 111)⟩⟩,⟨⟨(R u65 Z202 65),(R u4 Z1836 4),(R u121 Z2945 121),Z5842⟩,⟨(R u68 Z577 68),(R Z2082 u120 120),Z3355,(R (R Z6852 u46 46) u110 110)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R u45 Z2320 45) u46 46) u61 61),Z3806,(R (R Z7358 u46 46) u110 110)⟩,⟨Z1495,(R u53 Z2721 53),(R (R Z5198 u23 23) u87 87),(R (R (R Z7791 u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R (R (R (R Z302 u3 3) u8 8) u15 15) u23 23),(R u117 Z1903 117),(R u121 Z3036 121),Z6318⟩,⟨(R (R Z650 u78 78) u109 109),Z2176,Z3563,(R (R Z7023 u46 46) u110 110)⟩,⟨(R u117 Z1069 117),(R (R Z2475 u46 46) u64 64),Z3868,(R (R Z7449 u46 46) u110 110)⟩,⟨(R (R Z1549 u78 78) u96 96),(R u117 Z2745 117),(R (R Z5262 u23 23) u87 87),(R (R (R Z7843 u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z415 65),Z1977,Z3197,(R Z6642 u111 111)⟩,⟨(R u79 Z737 79),(R Z2215 u59 59),Z3633,(R Z7118 u28 28)⟩,⟨Z1320,(R u121 (R u117 Z2538 117) 121),(R (R (R (R Z5062 u22 22) u23 23) u86 86) u87 87),(R Z7582 u28 28)⟩,⟨(R u65 Z1692 65),(R u56 (R u53 Z2808 53) 56),Z5330,(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1805,(R u121 Z2933 121),Z5667⟩,⟨(R (R Z515 u3 3) u15 15),(R u56 Z2036 56),(R (R Z3311 u120 120) u124 124),Z6769⟩,⟨(R u65 Z845 65),Z2275,Z3739,(R (R Z7261 u46 46) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),Z2665,(R (R Z5137 u22 22) u86 86),(R (R (R Z7728 u28 28) u46 46) u110 110)⟩⟩,⟨⟨(R u65 Z212 65),(R u68 Z1851 68),(R u60 (R u57 Z2949 57) 60),(R Z6058 u28 28)⟩,⟨(R u68 Z586 68),(R u57 (R u45 Z2102 45) 57),Z3385,(R Z6871 u111 111)⟩,⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R u45 Z2404 45),Z3829,(R (R Z7384 u46 46) u110 110)⟩,⟨Z1499,(R u53 Z2728 53),(R (R Z5224 u23 23) u87 87),(R Z7802 u64 64)⟩⟩,⟨⟨(R u79 Z322 79),Z1924,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z6386 u46 46) u110 110)⟩,⟨(R u14 Z657 14),(R Z2183 u110 110),Z3575,(R Z7042 u28 28)⟩,⟨(R u121 Z1268 121),Z2497,Z3876,(R Z7476 u111 111)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R u117 Z2751 117),(R (R Z5271 u23 23) u87 87),(R (R Z7847 u64 64) u111 111)⟩⟩,⟨⟨(R u65 Z424 65),Z1995,(R Z3207 u110 110),Z6666⟩,⟨(R u79 Z745 79),Z2224,Z3675,(R (R Z7133 u46 46) u110 110)⟩,⟨Z1328,Z2560,(R (R (R (R Z5067 u22 22) u23 23) u86 86) u87 87),(R Z7691 u28 28)⟩,⟨Z1706,(R u53 Z2820 53),Z5402,Z1706⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z1815 u67 67),(R u121 Z2937 121),Z5720⟩,⟨(R (R Z543 u67 67) u91 91),Z2058,(R (R (R Z3316 u96 96) u120 120) u124 124),Z6791⟩,⟨Z859,Z2290,Z3760,Z7297⟩,⟨(R Z1473 u61 61),(R u60 (R u56 Z2677 56) 60),(R (R Z5148 u22 22) u86 86),(R (R Z7755 u46 46) u110 110)⟩⟩,⟨⟨Z225,(R u68 Z1859 68),(R u57 Z2953 57),Z6214⟩,⟨(R u68 Z592 68),(R u121 Z2123 121),Z3422,(R (R (R Z6880 u46 46) u64 64) u110 110)⟩,⟨(R u68 Z1006 68),(R u45 Z2415 45),Z3837,(R (R (R Z7394 u46 46) u64 64) u110 110)⟩,⟨(R u14 Z1506 14),(R (R u53 Z2736 53) u61 61),(R (R Z5233 u23 23) u87 87),(R (R (R Z7827 u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R u68 Z367 68),Z1963,(R u121 (R u117 Z3142 117) 121),(R (R (R Z6518 u28 28) u46 46) u110 110)⟩,⟨(R u14 Z664 14),(R Z2188 u110 110),Z3594,(R (R Z7064 u46 46) u110 110)⟩,⟨(R u121 Z1280 121),(R (R Z2501 u110 110) u111 111),Z3881,(R (R (R Z7483 u46 46) u110 110) u111 111)⟩,⟨(R u79 Z1595 79),(R u56 (R u53 Z2756 53) 56),(R (R Z5283 u23 23) u87 87),(R u79 Z1595 79)⟩⟩,⟨⟨(R u65 Z431 65),Z2009,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z6690 u46 46) u110 110) u111 111)⟩,⟨(R (R u79 Z755 79) u111 111),(R Z2238 u111 111),Z3689,(R (R Z7154 u46 46) u110 110)⟩,⟨Z1336,Z2607,(R (R Z5074 u22 22) u86 86),(R (R Z7696 u28 28) u64 64)⟩,⟨(R Z1738 u2 2),(R (R Z2857 u87 87) u120 120),Z5525,(R Z1738 u2 2)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R u4 Z1822 4),(R u121 Z2941 121),Z5756⟩,⟨(R u4 Z557 4),(R Z2077 u120 120),Z3339,(R Z6833 u28 28)⟩,⟨Z905,(R Z2294 u124 124),Z3784,(R Z7343 u28 28)⟩,⟨Z1479,(R Z2715 u120 120),(R (R Z5172 u22 22) u86 86),(R (R Z7764 u46 46) u110 110)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z1871,(R u121 Z2979 121),(R (R Z6278 u46 46) u110 110)⟩,⟨(R u45 Z618 45),(R Z2159 u46 46),Z3456,(R (R (R Z6988 u28 28) u46 46) u110 110)⟩,⟨Z1023,Z2459,Z3859,(R (R (R Z7440 u28 28) u46 46) u110 110)⟩,⟨(R u14 Z1519 14),(R u117 Z2741 117),(R (R Z5257 u23 23) u87 87),(R (R (R Z7837 u46 46) u110 110) u111 111)⟩⟩,⟨⟨(R Z384 u88 88),Z1973,(R (R Z3180 u61 61) u64 64),(R (R Z6614 u46 46) u110 110)⟩,⟨(R u79 Z732 79),Z2196,Z3614,(R (R Z7078 u46 46) u110 110)⟩,⟨(R Z1311 u28 28),(R u57 (R u53 Z2512 53) 57),Z3886,(R Z7488 u64 64)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R u117 Z2785 117),(R (R Z5302 u23 23) u87 87),(R u32 (R u24 Z1620 24) 32)⟩⟩,⟨⟨(R Z464 u2 2),(R Z2024 u111 111),Z3244,(R (R Z6705 u64 64) u111 111)⟩,⟨(R u32 (R u14 Z770 14) 32),Z2243,Z3719,(R (R Z7168 u46 46) u110 110)⟩,⟨Z1340,Z2613,(R (R Z5104 u22 22) u86 86),(R Z7712 u28 28)⟩,⟨Z1755,(R u56 (R u24 Z2878 24) 56),Z5542,Z1755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14775 ok14775)
