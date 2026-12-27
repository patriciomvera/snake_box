import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963882479503720524) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 95664223289390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 124807186726972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1720444884832075838) (lf 990900779739562006) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 9597722763) (lf 981883680853491740) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 116554675683382) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653084887) (lf 7674566187574735667212) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178809) (lf 990893083829141536) (lf 3178809) (lf 3178809))) (node (node (lf 1220629) (lf 7527082316872943042590) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 112158642536524) (lf 3825639449) (lf 3825639449)) (node (lf 1859747) (lf 78069486534670) (lf 1859747) (lf 1859747)) (node (lf 3424615) (lf 990895283926171696) (lf 3424615) (lf 3424615))) (node (node (lf 33537050976269) (lf 837764095402262572) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926090784102505085681668) (lf 124804502372372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 202317522370640) (lf 6936768486617095995412) (lf 202317522370640) (lf 202317522370640)) (node (lf 86870478929950) (lf 122060556402776) (lf 86870478929950) (lf 86870478929950)))) (node (node (node (lf 1335435) (lf 116557293060180) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 918833285265195060) (lf 15637815465) (lf 15637815465)) (node (lf 14027391120) (lf 972891875365814352) (lf 14027391120) (lf 14027391120)) (node (lf 3260685) (lf 91263626166298) (lf 3260685) (lf 3260685))) (node (node (lf 918828891648401540) (lf 954865381221548060) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 8043699252721969889338) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061472918) (lf 7969786150348663422988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 1044949473497317408) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 7822257243650597011486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550815914) (lf 8043744303011894837332) (lf 12550815914) (lf 12550815914)) (node (lf 9076870067985174806694) (lf 7674692289463813898254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 1044938479991488568) (lf 3391859) (lf 3391859))) (node (node (lf 88521357582479) (lf 954857685714108460) (lf 88521357582479) (lf 88521357582479)) (node (lf 1035937878814244998) (lf 124807857881114) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 990895282047123476) (lf 2007251) (lf 2007251)) (lf 954857687928700972))) (node (node (node (lf 319495) (lf 9060728932) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 954862085505450036) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 6124958620587021942796) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 120958896013338) (lf 3277079) (lf 3277079))) (node (node (lf 1140973581) (lf 6443089948) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 8486457139288823463994) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 936825693676224524) (lf 119311374549144) (lf 119311374549144)) (node (lf 3408207) (lf 7969840206738331500580) (lf 3408207) (lf 3408207))) (node (node (lf 3825410071) (lf 954849988864278558) (lf 3825410071) (lf 3825410071)) (node (lf 12685058221) (lf 119853479100506) (lf 12685058221) (lf 12685058221)) (node (lf 1941731) (lf 675621312126959636) (lf 1941731) (lf 1941731)) (node (lf 3408255) (lf 1044942878306500668) (lf 3408255) (lf 3408255))) (node (node (lf 10625756950164750401552) (lf 810743596881182766) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012101) (lf 1022420480512458788) (lf 15638012101) (lf 15638012101)) (node (lf 2007253) (lf 936831191234068502) (lf 2007253) (lf 2007253)) (lf 954858787440328750))) (node (node (node (lf 1187973) (lf 94564711235612) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 102261292744758) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 6124994649384040972300) (lf 134704738771093) (lf 134704738771093)) (node (lf 3260711) (lf 14899970074) (lf 3260711) (lf 3260711))) (node (node (lf 14026940557) (lf 8456536092) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 963882476215320652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804045) (lf 6493920524759159963662) (lf 14832804045) (lf 14832804045)) (node (lf 3490139) (lf 846767993571999782) (lf 3490139) (lf 3490139))) (node (node (lf 14563942553) (lf 7822230229749414133804) (lf 14563942553) (lf 14563942553)) (node (lf 1548449) (lf 1022431474018287628) (lf 1548449) (lf 1548449)) (node (lf 7315497005) (lf 7674566191972782178324) (lf 7315497005) (lf 7315497005)) (node (lf 116557158711324) (lf 122059749982270) (lf 116557158711324) (lf 116557158711324))) (node (node (lf 88255274414891845003001860) (lf 7822338317239982850094) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921925) (lf 1022418282294476848) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716105818200) (lf 7674593214670058078230) (lf 206716105818200) (lf 206716105818200)) (lf 9060335670)))) (node (node (node (node (lf 155659) (lf 116553870327815) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 918833285130797108) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 127558584074300) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 1044949472826228758) (lf 3449251) (lf 3449251))) (node (node (lf 13624270987) (lf 98964502642716) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 117654455762998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 7231862344203410636812) (lf 135804250415255) (lf 135804250415255)) (node (lf 3359035) (lf 7674692299359418548256) (lf 3359035) (lf 3359035))) (node (node (lf 83417800140907063963435012) (lf 810734802801426462) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399019) (lf 981901273039798350) (lf 34638710399019) (lf 34638710399019)) (node (lf 107598678076771388835266596) (lf 122055320354830) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3441003) (lf 122057602351152) (lf 3441003) (lf 3441003))) (node (node (lf 10478020865789331144716) (lf 7822338316140471222316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111747322053) (lf 124809334915092) (lf 117111747322053) (lf 117111747322053)) (node (lf 958563) (lf 1044931880505704468) (lf 958563) (lf 958563)) (lf 86870479110174))) (node (node (node (lf 1597603) (lf 117656670437462) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 918833286741590068) (lf 3154485291) (lf 3154485291)) (node (lf 6107603027) (lf 120960238706768) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 846773490995822618) (lf 3244303) (lf 3244303))) (node (node (lf 81604190059559036492267526) (lf 1035930175722176540) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959873587) (lf 918836587021303866) (lf 3959873587) (lf 3959873587)) (node (lf 5973401685) (lf 6936804511016068513804) (lf 5973401685) (lf 5973401685)) (node (lf 3260741) (lf 6789194542823244169252) (lf 3260741) (lf 3260741))) (node (node (lf 87421443301523) (lf 8486340030305348829214) (lf 87421443301523) (lf 87421443301523)) (node (lf 33539064438813) (lf 981901273442500692) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108541313192) (lf 936826793187852302) (lf 128108541313192) (lf 128108541313192)) (node (lf 3252619) (lf 990906279579484216) (lf 3252619) (lf 3252619))) (node (node (lf 87971601760398) (lf 963864886713696300) (lf 87971601760398) (lf 87971601760398)) (node (lf 4899528773) (lf 1022408385615937568) (lf 4899528773) (lf 4899528773)) (node (lf 2023603) (lf 122055723302932) (lf 2023603) (lf 2023603)) (lf 94567060504620))) (node (node (node (lf 1368199) (lf 837756396002066460) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 981883681256456244) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 666609712409772044) (lf 46734814781461) (lf 46734814781461)) (node (lf 3375389) (lf 114354578505754) (lf 3375389) (lf 3375389))) (node (node (lf 2214731789) (lf 116554675683356) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 963872583295090746) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558312547387064346) (lf 990899679556829196) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3424597) (lf 936838887815757860) (lf 3424597) (lf 3424597))) (node (node (lf 5972893717) (lf 981871588641816606) (lf 5972893717) (lf 5972893717)) (node (lf 34638576082975) (lf 119855223963738) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958091) (lf 828743699054936084) (lf 1958091) (lf 1958091)) (node (lf 3539327) (lf 990906279847919676) (lf 3539327) (lf 3539327))) (node (node (lf 2617548835) (lf 95662746550318) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 124809335046180) (lf 1663051) (lf 1663051)) (node (lf 1040503) (lf 127553415364630) (lf 1040503) (lf 1040503)) (lf 95666437914670))) (node (node (node (lf 1253521) (lf 837765192095219740) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 963882476215304246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 990874390789013516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440941) (lf 6936714450018637217824) (lf 3440941) (lf 3440941))) (node (node (lf 1204243) (lf 7527046288075924013086) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 112158642389068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610177982622) (lf 675618011176157198) (lf 122610177982622) (lf 122610177982622)) (node (lf 3408225) (lf 936839987327385638) (lf 3408225) (lf 3408225))) (node (node (lf 50031738724379) (lf 810742499382820908) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 1022413881966198798) (lf 1450145) (lf 1450145)) (node (lf 1957999) (lf 1044923084412551188) (lf 1957999) (lf 1957999)) (node (lf 6442680327) (lf 15571075134) (lf 6442680327) (lf 6442680327))) (node (node (lf 774711505958748292) (lf 918829989951537198) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249124496039062568972) (lf 1022431476434206768) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040507) (lf 7674674279463350894614) (lf 1040507) (lf 1040507)) (lf 9060483126)))) (node (node (node (node (lf 548899) (lf 9060515918) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 98962757828660) (lf 11342766245) (lf 11342766245)) (node (lf 5436448841) (lf 114357464334398) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 87965091233818) (lf 3211529) (lf 3211529))) (node (node (lf 42334217805837) (lf 116553870131228) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 119855223881782) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 999889286625263628) (lf 135804653068487) (lf 135804653068487)) (node (lf 3506491) (lf 936836688792502304) (lf 3506491) (lf 3506491))) (node (node (lf 117110136283283) (lf 954849988058726430) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665754) (lf 981902372551442510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777063) (lf 999887087736193038) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375473) (lf 990910677089189936) (lf 3375473) (lf 3375473))) (node (node (lf 34636831121435) (lf 918828890439909420) (lf 34636831121435) (lf 34636831121435)) (node (lf 954875284410613892) (lf 1022420479572934678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974931) (lf 7674674278363839266836) (lf 974931) (lf 974931)) (lf 783720902088310828))) (node (node (node (lf 303109) (lf 119855827943514) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 981883680853704756) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 124809335472216) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 122057602236442) (lf 3195157) (lf 3195157))) (node (node (lf 96216999387275) (lf 963882476215304220) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824099) (lf 102261024473146) (lf 12550824099) (lf 12550824099)) (node (lf 6510288921) (lf 1044936278015410188) (lf 6510288921) (lf 6510288921)) (node (lf 3227975) (lf 1044931881579446308) (lf 3227975) (lf 3227975))) (node (node (lf 711652314142883974) (lf 7896125284738862252062) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685107381) (lf 1035944469373648980) (lf 12685107381) (lf 12685107381)) (node (lf 1007727) (lf 990900779202691086) (lf 1007727) (lf 1007727)) (node (lf 3449251) (lf 122060556140600) (lf 3449251) (lf 3449251))) (node (node (lf 122056462221454) (lf 981879285223211052) (lf 122056462221454) (lf 122056462221454)) (node (lf 5973286981) (lf 1022424878290599968) (lf 5973286981) (lf 5973286981)) (node (lf 1108019663920054450) (lf 999913476418306068) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 810743599364210734))) (node (node (node (lf 335897) (lf 86869874556956) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 98964503003188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308434414017740820) (lf 6936642381429482881036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178785) (lf 15569764378) (lf 3178785) (lf 3178785))) (node (node (lf 5436088337) (lf 117654187327516) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 981886981804605498) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253867210) (lf 999913475881435148) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178841) (lf 999913477492047908) (lf 3178841) (lf 3178841))) (node (node (lf 10268893333) (lf 86869875130398) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 1022398488668962828) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663147) (lf 972858889278275604) (lf 1663147) (lf 1663147)) (node (lf 98965106622492) (lf 999917877149237308) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 11476983971) (lf 95665967775790) (lf 11476983971) (lf 11476983971)) (node (lf 6107521091) (lf 1022418281623388198) (lf 6107521091) (lf 6107521091)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679)) (lf 98964972421172))) (node (node (node (lf 1646745) (lf 95663954444316) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 112158642372662) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002017000365523092) (lf 76969974906892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211569) (lf 990883188224344096) (lf 3211569) (lf 3211569))) (node (node (lf 5570207763) (lf 774706005782396958) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930775) (lf 963882476886474828) (lf 34638441930775) (lf 34638441930775)) (node (lf 193520556769360) (lf 7305586271203111387150) (lf 193520556769360) (lf 193520556769360)) (node (lf 3514795) (lf 6936804530807277813808) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 94564442882092) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 127558583697422) (lf 5570601027) (lf 5570601027)) (node (lf 909359) (lf 7231862348601457147924) (lf 909359) (lf 909359)) (node (lf 8926511132) (lf 999917877820325958) (lf 8926511132) (lf 8926511132))) (node (node (lf 56628540203047) (lf 8043735274921919152174) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 846777891659677752) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007229) (lf 7969840199041750106134) (lf 2007229) (lf 2007229)) (lf 918836587491065914)))) (node (node (node (node (lf 1204359) (lf 981901275925528660) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 837768491972378676) (lf 11879653541) (lf 11879653541)) (node (lf 14027423944) (lf 1022435875822960708) (lf 14027423944) (lf 14027423944)) (node (lf 3326217) (lf 127554086502426) (lf 3326217) (lf 3326217))) (node (node (lf 112711552835723) (lf 6711328796) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 8456536118) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 6789194529629104635916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277117) (lf 990900780410650656) (lf 3277117) (lf 3277117))) (node (node (lf 954862087049461892) (lf 86868129923102) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103366643826858) (lf 6711672910) (lf 103366643826858) (lf 103366643826858)) (node (lf 135805189808295) (lf 999895883829346318) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 7674692312553558081592) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 94566456344620) (lf 17044242358287) (lf 17044242358287)) (node (lf 118210990497987) (lf 124805307432986) (lf 118210990497987) (lf 118210990497987)) (node (lf 679987) (lf 846758097967349780) (lf 679987) (lf 679987)) (lf 94567060127788))) (node (node (node (lf 1351813) (lf 126452897726560) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 7896161325630509187124) (lf 11745452195) (lf 11745452195)) (node (lf 14698602707) (lf 127558584303704) (lf 14698602707) (lf 14698602707)) (node (lf 3326229) (lf 122058139172890) (lf 3326229) (lf 3326229))) (node (node (lf 783705509597364358) (lf 112158642372636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 7896161328929044070458) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311374647496) (lf 7969840193544191967244) (lf 119311374647496) (lf 119311374647496)) (node (lf 3440973) (lf 7969822192339821985828) (lf 3440973) (lf 3440973))) (node (node (lf 963857191810515078) (lf 86867861684254) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685107373) (lf 981902374967394390) (lf 12685107373) (lf 12685107373)) (node (lf 811051) (lf 122060555796494) (lf 811051) (lf 811051)) (node (lf 3219847) (lf 122058407657532) (lf 3219847) (lf 3219847))) (node (node (lf 10625473221738958618640) (lf 94566456524844) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270279) (lf 124809335013408) (lf 14564270279) (lf 14564270279)) (node (lf 958517) (lf 720658405899059222) (lf 958517) (lf 958517)) (lf 837765197128482862))) (node (node (node (lf 1187975) (lf 837764092583575580) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 102259816349750) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 7969660049559096819724) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195173) (lf 120960238354458) (lf 3195173) (lf 3195173))) (node (node (lf 11879456911) (lf 1035947767908483100) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 1035930175722520634) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060489244874) (lf 122060555780108) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359067) (lf 1044931881713664038) (lf 3359067) (lf 3359067))) (node (node (lf 10805780629) (lf 783720901618548780) (lf 10805780629) (lf 10805780629)) (node (lf 12685090993) (lf 1022408384273760268) (lf 12685090993) (lf 12685090993)) (node (lf 893005) (lf 6051252713483388846100) (lf 893005) (lf 893005)) (node (lf 102263641554972) (lf 122058944577598) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 55528357437477) (lf 837765194645454894) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 1022431475763118118) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 7674584207470803320854) (lf 7986667575) (lf 7986667575)) (lf 98964972798004))) (node (node (node (lf 1006739467) (lf 837768490630152220) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 6711525430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419557713788950) (lf 127552744275980) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3391797) (lf 1044931881311010848) (lf 3391797) (lf 3391797))) (node (node (lf 14161191059) (lf 7822203200455068467230) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 981896875664425036) (lf 3825655861) (lf 3825655861)) (node (lf 827491) (lf 999881590177972238) (lf 827491) (lf 827491)) (node (lf 3457381) (lf 7231970450385677025328) (lf 3457381) (lf 3457381))) (node (node (lf 33537051025421) (lf 837764093925867564) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 1022418280415428628) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 1044925283435839508) (lf 8523735087) (lf 8523735087)) (node (lf 86865042718725) (lf 999917878491414608) (lf 86865042718725) (lf 86865042718725))) (node (node (lf 127005338427555) (lf 981880382721572910) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 936849884207251512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134156258083004) (lf 936831191234363414) (lf 134156258083004) (lf 134156258083004)) (lf 102263507681338))))) (node (node (node (node (node (lf 90119) (lf 981896874993221639) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 95665968119854) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 1022424880169648188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 14093884496544902529086) (lf 999907978994302998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476770955) (lf 98962489376796) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 116554944118838) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881943) (lf 990879888347234316) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211577) (lf 1044936279357587488) (lf 3211577) (lf 3211577))) (node (node (lf 29139004465171) (lf 7822230222052832739358) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511025036863824265240) (lf 1035940071327170636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 64328208785445) (lf 936826793187557390) (lf 64328208785445) (lf 64328208785445)) (node (lf 3457383) (lf 999902483180912688) (lf 3457383) (lf 3457383))) (node (node (lf 10477894764999764770828) (lf 8486340038001930223660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 1022424877485293588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 202317522370608) (lf 792714902438805524) (lf 202317522370608) (lf 202317522370608)) (node (lf 954849991481524254) (lf 127558114541656) (lf 954849991481524254) (lf 954849991481524254)))) (node (node (node (lf 1597579) (lf 116557159055444) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 7822338320538517733428) (lf 15637881001) (lf 15637881001)) (node (lf 114912656949392) (lf 1022435876628267088) (lf 114912656949392) (lf 114912656949392)) (node (lf 3326221) (lf 120957419438106) (lf 3326221) (lf 3326221))) (node (node (lf 1171471) (lf 981886979388424220) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 918836585008037946) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 990888684440387596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178821) (lf 990910676015448096) (lf 3178821) (lf 3178821))) (node (node (lf 84023517438318590189256710) (lf 7896044219945569435678) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 963886874932985940) (lf 1548349) (lf 1548349)) (node (lf 15638249672) (lf 7969840194643703595022) (lf 15638249672) (lf 15638249672)) (node (lf 3424627) (lf 936849882932035640) (lf 3424627) (lf 3424627))) (node (node (lf 122606352326807) (lf 954857687458938924) (lf 122606352326807) (lf 122606352326807)) (node (lf 8486466154191170060422) (lf 124808529051674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007219) (lf 999902481301864468) (lf 2007219) (lf 2007219)) (lf 954857684640038919))) (node (node (node (lf 581639) (lf 783713199668314140) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 963869282746941492) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 6936615359831718608908) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 122058407641114) (lf 3293463) (lf 3293463))) (node (node (lf 2214731791) (lf 6711525404) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 954865384040333370) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311240331416) (lf 120955674804236) (lf 119311240331416) (lf 119311240331416)) (node (lf 3457359) (lf 990895283120865316) (lf 3457359) (lf 3457359))) (node (node (lf 5972893719) (lf 954849989132714014) (lf 5972893719) (lf 5972893719)) (node (lf 34638576148527) (lf 1035947767908532314) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941707) (lf 7674521155976508391444) (lf 1941707) (lf 1941707)) (node (lf 3441023) (lf 7674737350748855124028) (lf 3441023) (lf 3441023))) (node (node (lf 10805829785) (lf 810743598894448686) (lf 10805829785) (lf 10805829785)) (node (lf 14564335817) (lf 1022424878559035428) (lf 14564335817) (lf 14564335817)) (node (lf 2007221) (lf 972859988789903382) (lf 2007221) (lf 2007221)) (lf 981880385204600878))) (node (node (node (lf 1253509) (lf 94566456066076) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 102263037575222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 6936651388628737638412) (lf 121510330671253) (lf 121510330671253)) (node (lf 3309863) (lf 15571058714) (lf 3309863) (lf 3309863))) (node (node (lf 11879587985) (lf 126452293746716) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 981896874993238092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510666338508) (lf 6789068429939049660430) (lf 121510666338508) (lf 121510666338508)) (node (lf 3539291) (lf 7674692302657953431590) (lf 3539291) (lf 3539291))) (node (node (lf 14564139161) (lf 8043591158634331406380) (lf 14564139161) (lf 14564139161)) (node (lf 12416589985) (lf 1022435872064864268) (lf 12416589985) (lf 12416589985)) (node (lf 1941709) (lf 7969714097152671875092) (lf 1941709) (lf 1941709)) (node (lf 116553869918215) (lf 127557308121150) (lf 116553869918215) (lf 116553869918215))) (node (node (lf 99517413499043) (lf 7896125293534955274286) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 1022420481317765168) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716105818168) (lf 6936768487716607623190) (lf 206716105818168) (lf 206716105818168)) (lf 116553870131205)))) (node (node (node (node (lf 286731) (lf 117656804573262) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 98961281433652) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412365) (lf 124807723647038) (lf 53331750412365) (lf 53331750412365)) (node (lf 3514795) (lf 122060555862038) (lf 3514795) (lf 3514795))) (node (node (lf 909820592747806859) (lf 102258474139676) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1071953480082866318) (lf 119853210615862) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122609976631495) (lf 7674584201973245181964) (lf 122609976631495) (lf 122609976631495)) (node (lf 3391803) (lf 990895282852429856) (lf 3391803) (lf 3391803))) (node (node (lf 83418980732527781374738436) (lf 837756396002263070) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638710399003) (lf 116554675683406) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892455) (lf 720654009865863182) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 7969876242132420296752) (lf 3457387) (lf 3457387))) (node (node (lf 1302559) (lf 7896125292435443646508) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 124809469132820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 958547) (lf 6936804515414115024916) (lf 958547) (lf 958547)) (lf 1035914784774340638))) (node (node (node (lf 7158066364012550996100) (lf 117656804900950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 918833288486420532) (lf 3959791659) (lf 3959791659)) (node (lf 6107619411) (lf 124809469624400) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 96761184387098) (lf 3260687) (lf 3260687))) (node (node (lf 81605370651179753903570950) (lf 102263037575196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550840499) (lf 954865381221711930) (lf 12550840499) (lf 12550840499)) (node (lf 6510288983) (lf 828739301411323916) (lf 6510288983) (lf 6510288983)) (node (lf 3342661) (lf 6936768495413189017636) (lf 3342661) (lf 3342661))) (node (node (lf 118207768879251) (lf 837756400565698590) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661785629) (lf 981901273710936148) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108541313192) (lf 972855590743687182) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375481) (lf 999913478834225208) (lf 3375481) (lf 3375481))) (node (node (lf 999887088878010510) (lf 981879283209945132) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5436416071) (lf 1022413883174158368) (lf 5436416071) (lf 5436416071)) (node (lf 1859795) (lf 127553281441812) (lf 1859795) (lf 1859795)) (lf 1035922479140667399))) (node (node (node (lf 1630343) (lf 86866653331484) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8486484157588052852788) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 5903624713299868942348) (lf 48933972254741) (lf 48933972254741)) (node (lf 3391773) (lf 118753161887770) (lf 3391773) (lf 3391773))) (node (node (lf 3288473613) (lf 116554944118812) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 981886979791339578) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547386998810) (lf 1044942875085275148) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3490133) (lf 122056797044772) (lf 3490133) (lf 3490133))) (node (node (lf 3825475609) (lf 86868130267166) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705583) (lf 126450683117664) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958059) (lf 846758097832853524) (lf 1958059) (lf 1958059)) (node (lf 95666437472284) (lf 999913479102660668) (lf 95666437472284) (lf 95666437472284))) (node (node (lf 11208532131) (lf 954858784151748654) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 124809469263908) (lf 5302231115) (lf 5302231115)) (node (lf 974951) (lf 6125039690877872898070) (lf 974951) (lf 974951)) (lf 95666438127662))) (node (node (node (lf 1384593) (lf 918829986595848220) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 981896874993221686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117540287063797563540) (lf 1044917586317459468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3522861) (lf 7674584212968361459744) (lf 3522861) (lf 3522861))) (node (node (lf 1543675923) (lf 7822194193255813709854) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 954875277631717452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967062686) (lf 5903633721598635327502) (lf 14967062686) (lf 14967062686)) (node (lf 3440993) (lf 122056931262502) (lf 3440993) (lf 3440993))) (node (node (lf 50031738740763) (lf 837764092583657516) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442483872) (lf 1022420479036063758) (lf 103366442483872) (lf 103366442483872)) (node (lf 909415) (lf 6493992585651732906004) (lf 909415) (lf 909415)) (node (lf 9060483100) (lf 1044943978355015748) (lf 9060483100) (lf 9060483100))) (node (node (lf 810740302977712260) (lf 981880382318821422) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 1022435874480783408) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007707) (lf 990893083158052886) (lf 1007707) (lf 1007707)) (lf 8926298166)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060728910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1035926877187260468) (lf 11879653543) (lf 11879653543)) (node (lf 6510223437) (lf 118753900298302) (lf 6510223437) (lf 6510223437)) (node (lf 3227913) (lf 936836688792256538) (lf 3227913) (lf 3227913))) (node (node (lf 80999653353768227677749252) (lf 117653515976732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 6711672886) (lf 3288719405) (lf 3288719405)) (node (lf 122609976533143) (lf 747674508118507532) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522875) (lf 120957016981536) (lf 3522875) (lf 3522875))) (node (node (lf 117110136316053) (lf 963857187447685150) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550600218) (lf 117656200593486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135805324288199) (lf 6936723447322287325198) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408241) (lf 122060556075056) (lf 3408241) (lf 3408241))) (node (node (lf 18144022421519) (lf 981879282807193644) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 1022431474689376278) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 7969822183543728963604) (lf 974899) (lf 974899)) (lf 783720902222528556))) (node (node (node (lf 565253) (lf 119855828156506) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 98962489589812) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 122060287008856) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 846777889042399258) (lf 3227925) (lf 3227925))) (node (node (lf 96217938911371) (lf 981896874993221660) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550824083) (lf 102261292908602) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 846753699920838668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3342663) (lf 828752495550857252) (lf 3342663) (lf 3342663))) (node (node (lf 7895918115861830975622) (lf 918821191845249054) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107373) (lf 116556689047636) (lf 12685107373) (lf 12685107373)) (node (lf 909387) (lf 990906276760911886) (lf 909387) (lf 909387)) (node (lf 3473785) (lf 127558114279480) (lf 3473785) (lf 3473785))) (node (node (lf 1318945) (lf 94564711661612) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1022425977802244128) (lf 5973352521) (lf 5973352521)) (node (lf 2007157) (lf 990910675210141716) (lf 2007157) (lf 2007157)) (lf 95666437537838))) (node (node (node (lf 598041) (lf 783720896249823260) (lf 598041) (lf 598041)) (node (lf 90673421184014633310388236) (lf 98964503035956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307530437) (lf 666609714825691148) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 120959432949786) (lf 3211553) (lf 3211553))) (node (node (lf 5436219409) (lf 117656200593436) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 102261293056058) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060556427474) (lf 1044949472155140108) (lf 122060556427474) (lf 122060556427474)) (node (lf 3227993) (lf 127558248333348) (lf 3227993) (lf 3227993))) (node (node (lf 10805780631) (lf 783720896786710572) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672799) (lf 124803965206540) (lf 69823216672799) (lf 69823216672799)) (node (lf 1071986468854513834) (lf 120956211380244) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 8925921308) (lf 122060556173372) (lf 8925921308) (lf 8925921308))) (node (node (lf 12013854883) (lf 7527109347266800336942) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 124805710331942) (lf 13758980291) (lf 13758980291)) (node (lf 8523800663) (lf 990879889018322966) (lf 8523800663) (lf 8523800663)) (lf 837768495663366196))) (node (node (node (lf 1646761) (lf 95664222879772) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 116553870327862) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834291348) (lf 936825693675929612) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260721) (lf 6936768493214165762080) (lf 3260721) (lf 3260721))) (node (node (lf 1812127763) (lf 6641611579735509680158) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 963882477154910284) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556769312) (lf 7674521152677973508110) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375461) (lf 7674674293757002055728) (lf 3375461) (lf 3375461))) (node (node (lf 33537319477275) (lf 94564711317548) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 124804502077460) (lf 13356277955) (lf 13356277955)) (node (lf 8523735143) (lf 7674584206371291693076) (lf 8523735143) (lf 8523735143)) (node (lf 8455946247) (lf 122060556255302) (lf 8455946247) (lf 8455946247))) (node (node (lf 88858040197222780681601030) (lf 954858784957300782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 1022420481854636088) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941725) (lf 990895282181341206) (lf 1941725) (lf 1941725)) (lf 102263641718842)))) (node (node (node (node (lf 1335431) (lf 981901273039798279) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 7896044232040197341236) (lf 12416524453) (lf 12416524453)) (node (lf 114912656949392) (lf 127558584139844) (lf 114912656949392) (lf 114912656949392)) (node (lf 3178765) (lf 846766893925957658) (lf 3178765) (lf 3178765))) (node (node (lf 774698310208405636) (lf 8456159260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702673) (lf 918836583800078394) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 6936768482219049484300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309885) (lf 1044943975939096608) (lf 3309885) (lf 3309885))) (node (node (lf 954862087250813060) (lf 86869874753566) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12617998514) (lf 8456503374) (lf 12617998514) (lf 12617998514)) (node (lf 9076870068535266394310) (lf 6936804512115580141582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506545) (lf 7969840217733447778360) (lf 3506545) (lf 3506545))) (node (node (lf 34636696870935) (lf 7896161321232462676012) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023060679) (lf 124806918242330) (lf 127008023060679) (lf 127008023060679)) (node (lf 111830139851395718072385586) (lf 7305757411287486660628) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837764097616855084))) (node (node (node (lf 1613957) (lf 8926511200) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 8043735278220454035508) (lf 12550791339) (lf 12550791339)) (node (lf 14430134467) (lf 15235530972) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 103358254252058) (lf 3162391) (lf 3162391))) (node (node (lf 783713206245908614) (lf 116553870327836) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638579221) (lf 8043735281518988918842) (lf 31339638579221) (lf 31339638579221)) (node (lf 977398781112287384) (lf 990895281510252556) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3457357) (lf 1044936279626022948) (lf 3457357) (lf 3457357))) (node (node (lf 1253401) (lf 86868130119710) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 117654455844950) (lf 12685058221) (lf 12685058221)) (node (lf 614443) (lf 5903633724897170210836) (lf 614443) (lf 614443)) (node (lf 3416479) (lf 127555965796412) (lf 3416479) (lf 3416479))) (node (node (lf 87046200935750735069642768) (lf 810743594062610478) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638012103) (lf 124809469231136) (lf 15638012103) (lf 15638012103)) (node (lf 7852564565) (lf 747680004065935382) (lf 7852564565) (lf 7852564565)) (lf 837765192095219719))) (node (node (node (lf 1253511) (lf 918828887084204060) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 954865381221548086) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237781) (lf 990873291277369356) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260709) (lf 122059749982234) (lf 3260709) (lf 3260709))) (node (node (lf 14026940559) (lf 119855223881756) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 102263037919290) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733455565) (lf 127558248136716) (lf 121510733455565) (lf 121510733455565)) (node (lf 3391835) (lf 6936804525309719674918) (lf 3391835) (lf 3391835))) (node (node (lf 12416393365) (lf 810742494550982700) (lf 12416393365) (lf 12416393365)) (node (lf 12685090977) (lf 1022413881831981068) (lf 12685090977) (lf 12685090977)) (node (lf 892973) (lf 6789122476433113088020) (lf 892973) (lf 892973)) (node (lf 112155286536199) (lf 120959567183934) (lf 112155286536199) (lf 112155286536199))) (node (node (lf 55528894308389) (lf 837765194913890350) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504331) (lf 1022435873809694758) (lf 14698504331) (lf 14698504331)) (node (lf 16577781975) (lf 1044925283570057238) (lf 16577781975) (lf 16577781975)) (lf 98964973010996))) (node (node (node (lf 1812045835) (lf 918833285130780700) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 8456355894) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110882003) (lf 6493974566855176880140) (lf 122610110882003) (lf 122610110882003)) (node (lf 3424565) (lf 6936804522011184791584) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 783713203023888414) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 8486484170782192386124) (lf 3825655849) (lf 3825655849)) (node (lf 843875) (lf 720654007852548110) (lf 843875) (lf 843875)) (node (lf 3506533) (lf 7305757426680649449520) (lf 3506533) (lf 3506533))) (node (node (lf 18143888187405) (lf 7822257251347178405932) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505150531) (lf 846758100450377748) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449731119) (lf 6494001592850987663380) (lf 7449731119) (lf 7449731119)) (node (lf 86870478733342) (lf 122060556337232) (lf 86870478733342) (lf 86870478733342))) (node (node (lf 783718705347707014) (lf 981880382990008366) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 1022431476971077688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1720444884832141422) (lf 972859988790198294) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 102263507894330))))) (node (node (node (node (node (lf 155655) (lf 112159112331340) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 95665968152622) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 1022425979681292348) (lf 44535523106831) (lf 44535523106831)) (node (lf 3260675) (lf 990906277297782806) (lf 3260675) (lf 3260675))) (node (node (lf 13624254603) (lf 98962757812252) (lf 13624254603) (lf 13624254603)) (node (lf 792729753094504590) (lf 116556688949302) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804250415303) (lf 999887087601975308) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227961) (lf 846764695037116448) (lf 3227961) (lf 3227961))) (node (node (lf 29139004497941) (lf 810734800788160542) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716906541208) (lf 112158642569292) (lf 101716906541208) (lf 101716906541208)) (node (lf 13134604257418382426180) (lf 972855590743392270) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359083) (lf 1044938479454617648) (lf 3359083) (lf 3359083))) (node (node (lf 10478020867438799962132) (lf 837764097147093036) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 112713432342723) (lf 1022425976996937748) (lf 112713432342723) (lf 112713432342723)) (node (lf 1657385143260282928) (lf 7674638249566820237332) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 963857190736281630) (lf 15571075292) (lf 963857190736281630) (lf 963857190736281630)))) (node (node (node (lf 1335443) (lf 116556688949255) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 7896125296833490157620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 120960238510160) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 122056931065882) (lf 3162383) (lf 3162383))) (node (node (lf 43432789811215) (lf 102261024309276) (lf 43432789811215) (lf 43432789811215)) (node (lf 3691421747) (lf 918836585276473402) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 999895883695128588) (lf 1777753) (lf 1777753)) (node (lf 3195205) (lf 122060555943968) (lf 3195205) (lf 3195205))) (node (node (lf 84023517546404981246148614) (lf 8043618172535514284062) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 963886875201421396) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638249640) (lf 990895281644470286) (lf 15638249640) (lf 15638249640)) (node (lf 3506547) (lf 122058139222072) (lf 3506547) (lf 3506547))) (node (node (lf 122606352326799) (lf 963864884700430380) (lf 122606352326799) (lf 122606352326799)) (node (lf 1035945575395639430) (lf 15235514394) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023651) (lf 1044938477575569428) (lf 2023651) (lf 2023651)) (lf 981879285692973100))) (node (node (node (lf 1171591) (lf 810734797835190300) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 963869283015376948) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369477) (lf 639588117061419020) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326231) (lf 127555965779994) (lf 3326231) (lf 3326231))) (node (node (lf 3288473615) (lf 8456355868) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 963872581281824826) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 122055186432012) (lf 1794139) (lf 1794139)) (node (lf 3375445) (lf 999902482375606308) (lf 3375445) (lf 3375445))) (node (node (lf 2214797333) (lf 954849990877544478) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148511) (lf 119855223930970) (lf 34638576148511) (lf 34638576148511)) (node (lf 1941675) (lf 720657306387431444) (lf 1941675) (lf 1941675)) (node (lf 3473791) (lf 990900782289698876) (lf 3473791) (lf 3473791))) (node (node (lf 10805829777) (lf 837765192095285294) (lf 10805829777) (lf 10805829777)) (node (lf 15638077641) (lf 1022431475628900388) (lf 15638077641) (lf 15638077641)) (node (lf 16443416757) (lf 120956345597974) (lf 16443416757) (lf 16443416757)) (lf 981880385338818606))) (node (node (node (lf 1384581) (lf 810743593928343580) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 112155421147190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134705007206549) (lf 675616914080448524) (lf 134705007206549) (lf 134705007206549)) (node (lf 3375405) (lf 15571075098) (lf 3375405) (lf 3375405))) (node (node (lf 14027071633) (lf 774706000950558750) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 112156897558604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245099679) (lf 666610814337318926) (lf 122610245099679) (lf 122610245099679)) (node (lf 3318163) (lf 7969840207837843128358) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 810742497369554988) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 124809334849548) (lf 1515697) (lf 1515697)) (node (lf 1941677) (lf 990879888884105236) (lf 1941677) (lf 1941677)) (node (lf 119855827861532) (lf 120960775290942) (lf 119855827861532) (lf 119855827861532))) (node (node (lf 99517413531813) (lf 918829987938271278) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386436) (lf 124806381420592) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1693418338862694456) (lf 7674638250666331865110) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 116557158711350)))) (node (node (node (node (lf 548875) (lf 8926265422) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 963869282075590708) (lf 3825541157) (lf 3825541157)) (node (lf 5436465229) (lf 114355853721662) (lf 5436465229) (lf 5436465229)) (node (lf 3383707) (lf 127558248218646) (lf 3383707) (lf 3383707))) (node (node (lf 1155085) (lf 112155286749212) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 119853479051318) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976631447) (lf 7969732107153134878732) (lf 122609976631447) (lf 122609976631447)) (node (lf 3440955) (lf 999902482107170848) (lf 3440955) (lf 3440955))) (node (node (lf 83418980840614172431630340) (lf 918821190502891550) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 116554944118862) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219142) (lf 7674566188674247294990) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539307) (lf 7969930285327948841008) (lf 3539307) (lf 3539307))) (node (node (lf 18144022454295) (lf 918828888426643500) (lf 18144022454295) (lf 18144022454295)) (node (lf 918844288368394372) (lf 127558583746580) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958515) (lf 828743699457835028) (lf 958515) (lf 958515)) (lf 86870345105438))) (node (node (node (lf 106501) (lf 119855693693018) (lf 106501) (lf 106501)) (node (lf 3154468899) (lf 954862082686828596) (lf 3154468899) (lf 3154468899)) (node (lf 6107586627) (lf 127558584238160) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 936845484885409818) (lf 3326223) (lf 3326223))) (node (node (lf 81605370723237347941498886) (lf 112155421147164) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 963872580610670650) (lf 12148170915) (lf 12148170915)) (node (lf 6510288981) (lf 7674674273965792755724) (lf 6510288981) (lf 6510288981)) (node (lf 3162439) (lf 7969786163542802956324) (lf 3162439) (lf 3162439))) (node (node (lf 118208171548823) (lf 918821190637289502) (lf 118208171548823) (lf 118208171548823)) (node (lf 1423171021246464044) (lf 981901275455766612) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15638003880) (lf 120955809021966) (lf 15638003880) (lf 15638003880)) (node (lf 3408249) (lf 1044949475107930168) (lf 3408249) (lf 3408249))) (node (node (lf 122056529404054) (lf 981879283478380588) (lf 122056529404054) (lf 122056529404054)) (node (lf 5973286983) (lf 1022418281220735008) (lf 5973286983) (lf 5973286983)) (node (lf 1859763) (lf 7969930269934786052116) (lf 1859763) (lf 1859763)) (lf 94566926499884))) (node (node (node (lf 204817) (lf 86867861291036) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 981883683269722164) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308436063486623812) (lf 6051198665889813790732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3440925) (lf 14764458010) (lf 3440925) (lf 3440925))) (node (node (lf 5435957261) (lf 116556688949276) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 981886980059775034) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388194831515674) (lf 7969930265536739541004) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408215) (lf 1044942876695887908) (lf 3408215) (lf 3408215))) (node (node (lf 5972959257) (lf 1035914782559698974) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705567) (lf 8456536160) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859787) (lf 81368021418004) (lf 1859787) (lf 1859787)) (node (lf 95666571690012) (lf 1044949475376365628) (lf 95666571690012) (lf 95666571690012))) (node (node (lf 11476967587) (lf 981880382318624814) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 127558583877668) (lf 6107537483) (lf 6107537483)) (node (lf 974935) (lf 6789122477532624715798) (lf 974935) (lf 974935)) (lf 95665967710215))) (node (node (node (lf 1646737) (lf 95662746484764) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 112156629106742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 720652908340920332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3440943) (lf 990882088712699936) (lf 3440943) (lf 3440943))) (node (node (lf 1812111379) (lf 774706003769131038) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 954875277900152908) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967029918) (lf 6124994650483552600078) (lf 14967029918) (lf 14967029918)) (node (lf 3473761) (lf 127554489401382) (lf 3473761) (lf 3473761))) (node (node (lf 85231410240267290920763402) (lf 918828887084285996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1022431474152505358) (lf 1597507) (lf 1597507)) (node (lf 1040495) (lf 6936714443421567451156) (lf 1040495) (lf 1040495)) (node (lf 8926298140) (lf 990906280384790596) (lf 8926298140) (lf 8926298140))) (node (node (lf 810742502000967812) (lf 95663954706478) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793849485) (lf 124809335144496) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007675) (lf 846759197478977558) (lf 1007675) (lf 1007675)) (lf 8926511158)))) (node (node (node (node (lf 1204357) (lf 963886877550231636) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 98964502659124) (lf 12416524455) (lf 12416524455)) (node (lf 6510223433) (lf 15235514430) (lf 6510223433) (lf 6510223433)) (node (lf 3260681) (lf 120957016735770) (lf 3260681) (lf 3260681))) (node (node (lf 81000833945388945089052676) (lf 119852807667740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 126450683084854) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 7674593209172499939340) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195197) (lf 122056528609312) (lf 3195197) (lf 3195197))) (node (node (lf 810731505810817156) (lf 981871586225602590) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 119853479051342) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805324288167) (lf 999890386271125518) (lf 135805324288167) (lf 135805324288167)) (node (lf 3441009) (lf 846777889176649784) (lf 3441009) (lf 3441009))) (node (node (lf 34636831121431) (lf 94564443078700) (lf 34636831121431) (lf 34636831121431)) (node (lf 98530627489893313900199942) (lf 124809334931478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 990893083023835156) (lf 811091) (lf 811091)) (lf 810742499852582956))) (node (node (node (lf 1155205) (lf 8926298208) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 98962758025268) (lf 12550774955) (lf 12550774955)) (node (lf 14295916739) (lf 124809469689944) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 101159230963738) (lf 3277077) (lf 3277077))) (node (node (lf 6420178585566483398790) (lf 112156629106716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 837768498751226002) (lf 1035930175722340410) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441764553) (lf 7305757406889440149516) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375437) (lf 7231952429390097743908) (lf 3375437) (lf 3375437))) (node (node (lf 963853893275631750) (lf 918821192113684510) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548475) (lf 1035944469373681748) (lf 1548475) (lf 1548475)) (node (lf 909355) (lf 990910674807488526) (lf 909355) (lf 909355)) (node (lf 3506553) (lf 936852081955291196) (lf 3506553) (lf 3506553))) (node (node (lf 53328528793629) (lf 1035922479141093420) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512069) (lf 1022431475360464928) (lf 13490512069) (lf 13490512069)) (node (lf 958565) (lf 999917874464882708) (lf 958565) (lf 958565)) (lf 95661135872007))) (node (node (node (lf 598057) (lf 810742494416699420) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651596) (lf 1035926878798266420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307530389) (lf 7231790286609372577804) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 120959567183898) (lf 3244321) (lf 3244321))) (node (node (lf 9731956877) (lf 119853210615836) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 1035930175722487866) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060556427466) (lf 990910674673270796) (lf 122060556427466) (lf 122060556427466)) (node (lf 3277145) (lf 6936768496512700645414) (lf 3277145) (lf 3277145))) (node (node (lf 12416393367) (lf 6862972516317008347180) (lf 12416393367) (lf 12416393367)) (node (lf 69823216607263) (lf 1022405085738827788) (lf 69823216607263) (lf 69823216607263)) (node (lf 1941613) (lf 122055723008020) (lf 1941613) (lf 1941613)) (node (lf 9060139036) (lf 127558114312252) (lf 9060139036) (lf 9060139036))) (node (node (lf 12013887651) (lf 837765193437495342) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 1022425978204897318) (lf 14698520779) (lf 14698520779)) (node (lf 8523800631) (lf 999887088273063958) (lf 8523800631) (lf 8523800631)) (lf 918833288956182580))) (node (node (node (lf 7379454317793767374980) (lf 95665967710236) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 119852807864374) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 120955674509324) (lf 1761367) (lf 1761367)) (node (lf 3309873) (lf 7674638256163890004000) (lf 3309873) (lf 3309873))) (node (node (lf 10134659219) (lf 783713200205316126) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 963882478899740748) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556703776) (lf 7969669057857863204878) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391845) (lf 1044936280431329328) (lf 3391845) (lf 3391845))) (node (node (lf 15944730714125) (lf 94566456148012) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1022405086275698708) (lf 13624713411) (lf 13624713411)) (node (lf 7449927727) (lf 7969732111551181389844) (lf 7449927727) (lf 7449927727)) (node (lf 9060728860) (lf 127558248611910) (lf 9060728860) (lf 9060728860))) (node (node (lf 88859811084653856798556166) (lf 954858785225736238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 124806918291512) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941693) (lf 999902481436082198) (lf 1941693) (lf 1941693)) (lf 954865384510095418)))) (node (node (node (node (lf 1597575) (lf 116557293027412) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 837768493180338228) (lf 15637749925) (lf 15637749925)) (node (lf 114912656949392) (lf 124809335324742) (lf 114912656949392) (lf 114912656949392)) (node (lf 3195149) (lf 120957285203994) (lf 3195149) (lf 3195149))) (node (node (lf 918813498284261508) (lf 918836583665713180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 7822338323837052616762) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571222) (lf 792710504392294412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309887) (lf 7969930276531855818784) (lf 3309887) (lf 3309887))) (node (node (lf 1237015) (lf 7527109338470707314718) (lf 1237015) (lf 1237015)) (node (lf 12617998506) (lf 8456536142) (lf 12617998506) (lf 12617998506)) (node (lf 9076870068535266394278) (lf 7674674275065304383502) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539313) (lf 990895284463042616) (lf 3539313) (lf 3539313))) (node (node (lf 34636696870927) (lf 8043735273822407524396) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023044291) (lf 124807186710554) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023669) (lf 7674692292762348781588) (lf 2023669) (lf 2023669)) (lf 837764097751072812))) (node (node (node (lf 122887) (lf 9060728928) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 954862083492184116) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 15571116252) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 936852081955274778) (lf 3211543) (lf 3211543))) (node (node (lf 783713206178758790) (lf 117653516173340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286629) (lf 954865382027067450) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374647448) (lf 999902480764993548) (lf 119311374647448) (lf 119311374647448)) (node (lf 3490125) (lf 846766894060372004) (lf 3490125) (lf 3490125))) (node (node (lf 1677910037) (lf 86869874950174) (lf 1677910037) (lf 1677910037)) (node (lf 1548469) (lf 117656200675414) (lf 1548469) (lf 1548469)) (node (lf 109412288176133264657432618) (lf 6789077440436839301140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359103) (lf 7969876248729490063420) (lf 3359103) (lf 3359103))) (node (node (lf 10625756950164884652056) (lf 6862999539014284247086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14027399365) (lf 127558583844896) (lf 14027399365) (lf 14027399365)) (node (lf 7852564533) (lf 846759197344481302) (lf 7852564533) (lf 7852564533)) (lf 918829990421299246))) (node (node (node (lf 1384583) (lf 94563234840604) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 981886979388424246) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704738771141) (lf 999880490532110348) (lf 134704738771141) (lf 134704738771141)) (node (lf 3162407) (lf 120960775290906) (lf 3162407) (lf 3162407))) (node (node (lf 10805715085) (lf 6711672860) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 1035930177333149754) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853205) (lf 6051198666989325418510) (lf 14832853205) (lf 14832853205)) (node (lf 3440987) (lf 7674674288259443916838) (lf 3440987) (lf 3440987))) (node (node (lf 14563877013) (lf 6862999537914772619308) (lf 14563877013) (lf 14563877013)) (node (lf 1548473) (lf 1022418279878557708) (lf 1548473) (lf 1548473)) (node (lf 7315693645) (lf 6936696429023057936404) (lf 7315693645) (lf 7315693645)) (node (lf 9060335644) (lf 122059078811710) (lf 9060335644) (lf 9060335644))) (node (node (lf 55528894341157) (lf 837765196658720814) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 124809335062566) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16577773782) (lf 6936723451720333836310) (lf 16577773782) (lf 16577773782)) (lf 102258474139653))) (node (node (node (lf 1812062219) (lf 98961281417244) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 963886874261880886) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 6936696424625011425292) (lf 119311441748119) (lf 119311441748119)) (node (lf 3473717) (lf 7674674284960909033504) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 810734797969588254) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 981896877409255500) (lf 3825655833) (lf 3825655833)) (node (lf 1892579) (lf 747675606019424270) (lf 1892579) (lf 1892579)) (node (lf 3539301) (lf 7674692308155511570480) (lf 3539301) (lf 3539301))) (node (node (lf 33537319477269) (lf 8043618180232095678508) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042054213) (lf 1022420479438716948) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 747678906165018644) (lf 16040911023) (lf 16040911023)) (node (lf 837756401169678366) (lf 127558114476112) (lf 837756401169678366) (lf 837756401169678366))) (node (node (lf 8486285992611741450374) (lf 8486484154289517969454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 1022435875017654328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 14093884496544902529086) (lf 120956345892886) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 102263642112058))))) (node (node (node (node (node (lf 548871) (lf 112159112544332) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 837768490630168628) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551566) (lf 1022431477239513148) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 3416479) (lf 999913476552523798) (lf 3416479) (lf 3416479))) (node (node (lf 11476787339) (lf 1035926877187244060) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082866342) (lf 117654187327542) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441649815) (lf 6936714439023520940044) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309881) (lf 7231970441589584003104) (lf 3309881) (lf 3309881))) (node (node (lf 46732801187861) (lf 810734801056595998) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 963886874261880910) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 120955808727054) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391851) (lf 936845484885524528) (lf 3391851) (lf 3391851))) (node (node (lf 10478020867438799962124) (lf 918828887218683948) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117111478853827) (lf 1022431474555158548) (lf 117111478853827) (lf 117111478853827)) (node (lf 202317387923504) (lf 990888684977258516) (lf 202317387923504) (lf 202317387923504)) (lf 86870479077406))) (node (node (node (lf 1597587) (lf 981902375571374166) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 918833286473154612) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 124809335406672) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 828759092217905178) (lf 3211535) (lf 3211535))) (node (node (lf 43433863667727) (lf 102261292744732) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857203) (lf 8486421110491804434490) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1044931879968833548) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227973) (lf 127558114082848) (lf 3227973) (lf 3227973))) (node (node (lf 84023517546408279848181766) (lf 837756398552432670) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33539064504349) (lf 963886876946251860) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108541313192) (lf 999902480899211278) (lf 128108541313192) (lf 128108541313192)) (node (lf 3539315) (lf 7969930289725995352120) (lf 3539315) (lf 3539315))) (node (node (lf 122606218043535) (lf 963864884968865836) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 15571116058) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 936830091722735636) (lf 2023635) (lf 2023635)) (lf 94566926286892))) (node (node (node (lf 1237127) (lf 86865042718748) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 963869284760207412) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369429) (lf 7674485122781442850828) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277083) (lf 107756703432730) (lf 3277083) (lf 3277083))) (node (node (lf 5435957263) (lf 981901273039798300) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 8486466146488078221370) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1558312547387064394) (lf 127552744570892) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3391829) (lf 1044938478649311268) (lf 3391829) (lf 3391829))) (node (node (lf 3825410069) (lf 981871586628550686) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 1035947767908565082) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958115) (lf 738671705165348884) (lf 1958115) (lf 1958115)) (node (lf 3506559) (lf 7969930291925018607676) (lf 3506559) (lf 3506559))) (node (node (lf 88521290481808) (lf 918829986595913774) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638143177) (lf 1022435873675477028) (lf 15638143177) (lf 15638143177)) (node (lf 2023543) (lf 122055857225750) (lf 2023543) (lf 2023543)) (lf 95666572099630))) (node (node (node (lf 1646725) (lf 95661135872028) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 954875276826345526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704470204565) (lf 7674521151578461880332) (lf 134704470204565) (lf 134704470204565)) (node (lf 3391789) (lf 6789140497428692369440) (lf 3391789) (lf 3391789))) (node (node (lf 14027202705) (lf 6862963501421172195358) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1035940071326990412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967062742) (lf 999880490666328078) (lf 14967062742) (lf 14967062742)) (node (lf 3375457) (lf 999902482509824038) (lf 3375457) (lf 3375457))) (node (node (lf 50029859676187) (lf 810742497637990444) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 127558583681036) (lf 1515681) (lf 1515681)) (node (lf 15906480301) (lf 999887088138846228) (lf 15906480301) (lf 15906480301)) (node (lf 6442680325) (lf 14899970110) (lf 6442680325) (lf 6442680325))) (node (node (lf 6641602578041397330052) (lf 918829988206706734) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386380) (lf 1022425978875985968) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1693418338862694456) (lf 6936804516513626652694) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 119852807667717)))) (node (node (node (node (lf 286739) (lf 9060483150) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 98962489393204) (lf 3825606697) (lf 3825606697)) (node (lf 6510223439) (lf 124808529051710) (lf 6510223439) (lf 6510223439)) (node (lf 3178761) (lf 846764694902669338) (lf 3178761) (lf 3178761))) (node (node (lf 42334217707533) (lf 5234933788) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 1035947767908483126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 990882087370522636) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473723) (lf 1044938478380875808) (lf 3473723) (lf 3473723))) (node (node (lf 83418980840616371656237060) (lf 86866653528094) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665770) (lf 116556688949326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13208400242012121219110) (lf 990879888481452046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 990906279042613296) (lf 3285391) (lf 3285391))) (node (node (lf 18144022454287) (lf 918828888695078956) (lf 18144022454287) (lf 18144022454287)) (node (lf 954873085387358340) (lf 1022405086409916438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974947) (lf 7231952420594004721684) (lf 974947) (lf 974947)) (lf 86870479323166))) (node (node (node (lf 172037) (lf 119855693725786) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 963869282075787316) (lf 3959808043) (lf 3959808043)) (node (lf 6107586579) (lf 120960775381080) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 120958090608666) (lf 3178773) (lf 3178773))) (node (node (lf 81605370723245044590043142) (lf 954875276826345500) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12148170899) (lf 981886979388588090) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 990893082486964236) (lf 6510288969) (lf 6510288969)) (node (lf 3211591) (lf 999895885305741348) (lf 3211591) (lf 3211591))) (node (node (lf 118208171532435) (lf 7822338308443889827870) (lf 118208171532435) (lf 118208171532435)) (node (lf 1423171020843745308) (lf 116554944217172) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 909411) (lf 122055320649742) (lf 909411) (lf 909411)) (node (lf 3424633) (lf 990910677626060856) (lf 3424633) (lf 3424633))) (node (node (lf 122056529404046) (lf 8486484153190006341676) (lf 122056529404046) (lf 122056529404046)) (node (lf 5436416069) (lf 1022420480244023328) (lf 5436416069) (lf 5436416069)) (node (lf 1728691) (lf 990906277163565076) (lf 1728691) (lf 1728691)) (lf 94567060717612))) (node (node (node (lf 335889) (lf 86868129726492) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 98962758172724) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308436063486623764) (lf 6789068428839538032652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490077) (lf 14898675738) (lf 3490077) (lf 3490077))) (node (node (lf 3288604689) (lf 981902372551442460) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995733) (lf 8486484160886587736122) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388194831515674) (lf 990906276626694156) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424599) (lf 990906278237306916) (lf 3424599) (lf 3424599))) (node (node (lf 5973155865) (lf 86869875097630) (lf 5973155865) (lf 5973155865)) (node (lf 34638307647519) (lf 126452293746788) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859755) (lf 936830091722440724) (lf 1859755) (lf 1859755)) (node (lf 98964972404764) (lf 990910677894496316) (lf 98964972404764) (lf 98964972404764))) (node (node (lf 12013838499) (lf 95663954509870) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1022413883576811558) (lf 6107553867) (lf 6107553867)) (node (lf 974903) (lf 720658407912374294) (lf 974903) (lf 974903)) (lf 95666572345390))) (node (node (node (lf 1384601) (lf 954858784151683100) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 112156897542198) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 846753699786342412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178801) (lf 747685503234785312) (lf 3178801) (lf 3178801))) (node (node (lf 3422724115) (lf 774706004037566494) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 954875279644983372) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287299617) (lf 675618013592076302) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 127558248349734) (lf 3490145) (lf 3490145))) (node (node (lf 18143888236565) (lf 981879282806997036) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 124809334865934) (lf 4765294659) (lf 4765294659)) (node (lf 909391) (lf 738671706910261268) (lf 909391) (lf 909391)) (node (lf 8455946245) (lf 999913479773749318) (lf 8455946245) (lf 8455946245))) (node (node (lf 810742502202318980) (lf 95665967972398) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301381) (lf 127558583975984) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007261) (lf 7674692293861860409366) (lf 2007261) (lf 2007261)) (lf 9060728886)))) (node (node (node (node (lf 1138823) (lf 981901273039798277) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 7527109350565335220276) (lf 15637749927) (lf 15637749927)) (node (lf 6510223377) (lf 15571116094) (lf 6510223377) (lf 6510223377)) (node (lf 3293449) (lf 122056528363546) (lf 3293449) (lf 3293449))) (node (node (lf 81000834017446539126980612) (lf 6442893340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 8456503350) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 990883186882166796) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244349) (lf 990899680899006496) (lf 3244349) (lf 3244349))) (node (node (lf 954846693886673028) (lf 86867861487646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 119855223881806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108608413863) (lf 6936768483318561112078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457393) (lf 7231970454783723536440) (lf 3457393) (lf 3457393))) (node (node (lf 34636831121423) (lf 94564711514156) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217821732469624815622) (lf 127558583762966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 1044936278552281108) (lf 811059) (lf 811059)) (lf 94566925910060))) (node (node (node (lf 1220741) (lf 9060515936) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 98964502855732) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 122060287205464) (lf 14295916691) (lf 14295916691)) (node (lf 3293461) (lf 120958627545114) (lf 3293461) (lf 3293461))) (node (node (lf 711647915559436422) (lf 112156897542172) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 102263037739066) (lf 1482805) (lf 1482805)) (node (lf 119311441764505) (lf 7674692288364302270476) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391821) (lf 7674674287159932289060) (lf 3391821) (lf 3391821))) (node (node (lf 963857191877664902) (lf 918821193858514974) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107381) (lf 116556689080404) (lf 12685107381) (lf 12685107381)) (node (lf 811083) (lf 999917874062229518) (lf 811083) (lf 811083)) (node (lf 3187075) (lf 120958896029756) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777233) (lf 94566456492076) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399367) (lf 1022435873407041568) (lf 14027399367) (lf 14027399367)) (node (lf 958549) (lf 122060555845652) (lf 958549) (lf 958549)) (lf 95666571755566))) (node (node (node (lf 79791760605869320014184452) (lf 94561624227868) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 918836583665713206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117112149942421) (lf 7674512144379207122956) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 972891874627551258) (lf 3277089) (lf 3277089))) (node (node (lf 10805715087) (lf 119853479051292) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 102263037886522) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960977617098) (lf 999917873928011788) (lf 120960977617098) (lf 120960977617098)) (node (lf 3342681) (lf 999895885439959078) (lf 3342681) (lf 3342681))) (node (node (lf 14563877015) (lf 783720899605282860) (lf 14563877015) (lf 14563877015)) (node (lf 11732412989545260630046) (lf 1022407284762116108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 893029) (lf 127553281146900) (lf 893029) (lf 893029)) (node (lf 102263507337244) (lf 127558248529980) (lf 102263507337244) (lf 102263507337244))) (node (node (lf 1351717) (lf 8043618181331607306286) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 936839988602601510) (lf 13758980235) (lf 13758980235)) (node (lf 7986798647) (lf 1044923084546768918) (lf 7986798647) (lf 7986798647)) (lf 954862085975212084))) (node (node (node (lf 1138699) (lf 98959670804508) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 6443089974) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 122055186137100) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375413) (lf 990888685782564896) (lf 3375413) (lf 3375413))) (node (node (lf 12013707411) (lf 7527055295275178770462) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 981896875395989580) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 990874390923231246) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424613) (lf 846773491130138672) (lf 3424613) (lf 3424613))) (node (node (lf 33537051025429) (lf 7527109346167288709164) (lf 33537051025429) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 1022407285298987028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735119) (lf 990882087907393556) (lf 8523735119) (lf 8523735119)) (node (lf 783713205641134110) (lf 990910679236673616) (lf 783713205641134110) (lf 783713205641134110))) (node (node (lf 88859811120682653817520134) (lf 954858786970566702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629901) (lf 1022424879901212728) (lf 130306960629901) (lf 130306960629901)) (node (lf 1810621) (lf 1044938477709787158) (lf 1810621) (lf 1810621)) (lf 981886982408585274)))) (node (node (node (node (lf 1204363) (lf 116557158842452) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 837768495193604148) (lf 12416589993) (lf 12416589993)) (node (lf 14027423888) (lf 127558584156230) (lf 14027423888) (lf 14027423888)) (node (lf 3244301) (lf 122056796831770) (lf 3244301) (lf 3244301))) (node (node (lf 918828891447050372) (lf 102259816349724) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 7896125300132025040954) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 7674638245168773726220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 990906277968871456) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 837756397344473118) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366643826858) (lf 126452293746766) (lf 103366643826858) (lf 103366643826858)) (node (lf 9076843046387410583718) (lf 846754799432466446) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359091) (lf 999902483717783608) (lf 3359091) (lf 3359091))) (node (node (lf 34636696838159) (lf 954857685445673004) (lf 34636696838159) (lf 34636696838159)) (node (lf 963880284776317062) (lf 124807723647002) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2007267) (lf 7969840197942238478356) (lf 2007267) (lf 2007267)) (lf 918828890909671468))) (node (node (node (lf 188423) (lf 8926511204) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 954862083760619572) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 15571116254) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 972880879511109658) (lf 3227927) (lf 3227927))) (node (node (lf 1187857) (lf 119852807864348) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 954865382295502906) (lf 33538930286613) (lf 33538930286613)) (node (lf 977398781112287384) (lf 1044938477038698508) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3359055) (lf 7674692301558441803812) (lf 3359055) (lf 3359055))) (node (node (lf 2214797335) (lf 8043735266125826129950) (lf 2214797335) (lf 2214797335)) (node (lf 1548461) (lf 117656200708182) (lf 1548461) (lf 1548461)) (node (lf 1958125) (lf 6936651393026784149524) (lf 1958125) (lf 1958125)) (node (lf 3383707) (lf 990899682778054716) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884619280) (lf 7822230230848925761582) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564270277) (lf 1022418281489170468) (lf 14564270277) (lf 14564270277)) (node (lf 7852433461) (lf 82467533045782) (lf 7852433461) (lf 7852433461)) (lf 95666571952174))) (node (node (node (lf 1646727) (lf 94564442800156) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 102261024309302) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 1044916486805815308) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 122060286918682) (lf 3227943) (lf 3227943))) (node (node (lf 11879456909) (lf 8456503324) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 954875276826361932) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853197) (lf 6124985643284297842702) (lf 14832853197) (lf 14832853197)) (node (lf 3473755) (lf 1044936279760240678) (lf 3473755) (lf 3473755))) (node (node (lf 12416458905) (lf 810742496161595436) (lf 12416458905) (lf 12416458905)) (node (lf 1548465) (lf 1022420478901846028) (lf 1548465) (lf 1548465)) (node (lf 7315693613) (lf 720657308400746516) (lf 7315693613) (lf 7315693613)) (node (lf 116553869918213) (lf 120960238354494) (lf 116553869918213) (lf 116553869918213))) (node (node (lf 88253503491431971867082756) (lf 918829986730311726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 127558583894054) (lf 1679437) (lf 1679437)) (node (lf 7986683961) (lf 7305658333195195957270) (lf 7986683961) (lf 7986683961)) (lf 112159112134710))) (node (node (node (lf 2885902347) (lf 954862082686615580) (lf 2885902347) (lf 2885902347)) (node (lf 131403519221903) (lf 981901273039798326) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 720652910354235404) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522869) (lf 7969822190140798730272) (lf 3522869) (lf 3522869))) (node (node (lf 945853788350218387) (lf 6862999530218191224862) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639465) (lf 112156897706060) (lf 3825639465) (lf 3825639465)) (node (lf 1859779) (lf 828740400520052750) (lf 1859779) (lf 1859779)) (node (lf 3359079) (lf 7969840213335401267248) (lf 3359079) (lf 3359079))) (node (node (lf 33537319477261) (lf 837764095133827116) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042086981) (lf 846758102060990484) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040902830) (lf 6789194534027151147028) (lf 16040902830) (lf 16040902830)) (node (lf 918821194462494750) (lf 127558248693840) (lf 918821194462494750) (lf 918821194462494750))) (node (node (lf 1035920284480454790) (lf 981880384734838830) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 127558584041528) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1720444884832141374) (lf 122055857520662) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 112159246368844))))))
set_option maxRecDepth 524288 in
private def p25472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4e34986a10e923f92287c4fb0a1d0c4e1a6816b062216642f483130a76164c29a8fe50e821cec36d84cc8c1717a4305430f8bda0c3a18bc5ed062d0c462f68310862b17b418a44cb8bd6132a263c5eb098d13262f584c8899b17ac266450789f2141a12bc56104ad412e022904aa057011c815501d808a40727f1c0491fc53f6e1088fda9fbb01247ee409b81be026a175c04b05d53fd611a8ff4a0bb15dc7f7505b84223f2a0fdc04903f507f602481fc83ff01240ff4201809208021d1c04b07450e9602583a48743012c1d0439f80960e7a0f4c03903d13e9626f8fa4813f00d404f409d806a02721bbc4ff06ed046601b8118822f00dc08b4115806e045205cc045017102f602280bc8a4313f42904133808e04ca09ac047026904e60238138826f011c09b40bb808a02ea05ac045016902de02280b6814300d40504131808e04c282cc0370235147e27e851e8a3b13f428e451b89fa146a0f3c03903cd07be01c81ee83d700e40f541ed807207b21c6c03b07190e2e01d838a872300ec1c8438f80760e3a826c04520993ffe0248ffe9f8b00ec7e240898112154a82bc5b101fe414282ac54f048208fc2d89053887610f401550518a9e15340458ff2a09f3b5477882f31bc5413606d904b811202da824c55f03ba0942823c04b09354116218846ea08705bc0bd8c749ebb34bc7b084051eb941067c786f28baf13ec2ba85d703e2143a7c8c3cf1f2140fe0ba8b98a07b10ac26446c38e321b0a81dcc6f18fa05d47074c6f82de05ec6375039856a16c237cc2c50cfb1be438c867c8cd31bdc39886688a1314242cd503783ba2f0281ac20517bd40ce38c86f88ae715cc28646138e52184c02b46d580ae1b540ef46d18da218ee39b863a8e431cec390859aa06306ec3f7c7ef0c7d18c639c8630a05f19540e0502d81d6048a815c157026140a62de87238e621c8c2cd46798e7619e2418c6510c4b1cdc31246d38da61fbe39486548c3b1ce430e47cf8fde1ff41a187ce905f20c44178074a04f1b142275023906a20dc03a46d58cb2184230ac0570c2a1b52267c0db00e911ce1899023099d11ae23585a108e540960da84f49fef0acc1588ff6a0471a4c35086e29fd317b41a385fe9f7713d436ccfbb0db11b3e39886ce8a4b10cc29247058a7a16047f487048c0717b40b48602a0431a8434947038e321c0a7efc5ed068e3f7a35fc73f0d7d407e2e885730bf5407606c80b6a03715342d584d6a03315840488fb8a02f0f0403a4f8b87aa10cc26d84d69f133e2418f8f8b05620acc7fd50158856131a809c6572023185402b4f898aa208fc1208f888d0b1ca434246878dca1a1a807c5170a5140362b685fa8e171c2c29e4ff98b5e0ac41598ff909b1402e2068584a01308ec18e5007894a11b2802c73f0db118062f486008ddf01b403881c68c0f1adc30386e909e9182e2bb86008bff17542ff44bd8c161bba25cc5c108d9128625c8071097910de21a84370055126e25085a7093517f62bc85e90baa0d442fe50038bd217442b985fca00308842944fff89fa14040fe460d8c1a1c1429e46e18c161b827fec73b0db53fee1ed8ff987b200aa7fbc3d707a600aa20fc41f0db53fd619c856504c91c0638087429fe713fc280802a9fe310e427284d89fdf174c2fd46bb8e321aea7f6c55b081a0f2c04883e69fd73e3c3884fe98e7e1c427f3c56d1fcb17a42fe4fe383a608027f0c23b051519b633687018e621c02383c7070a793f7e154830e8e7b08bc15483168bf717a42fd46b58e7a1cfc35a4fdd83f615f40ff4fdb809207ec2be83628c2b1c3c30a42eb86e60e82170c0390422072c0f5425f85c2168c175409b806a097c04d41bd828a03b408481bd1fb318c439c86529faf10e42694fd5819206e27e9c0f901ee16c218cc2ab06313f461db841c9f9f16a42d784989f9b11ec24085b09d0739e41078e829f97072c0f44fc985c208742944fc785ca17141c74fc589fe0e327e1c049042a01d2338c20f06050006105800b000209240ef86710529122e248848b0b613efe1db84209f47012c1dd80748d731ab404e856704c91ab601a809a8ce319c432cc7390cb10d8e10886ac86b70d8c1ad8ef68d5b01240e581fe8c131cdc3564603862a1664266425783ba0cac12b45bb8bd217541a986028a131c8c398868c87d317a41a68fbf1f45095e1bf85bb012213e428486f70c1219a435c82570a760fa225dc06909751a2639f86889f8317a415485d5062e3efe7cf85fc9f7b3e842784fbb8e7e1b9a20fc6070e81106620c806d083d3ee620583cb07cd3e1e7c384d89f6f102c27a4fb5846a0ccc18e468b8bd21a2c34886070c161d0437085fb0a66132a12bc56104ad3ece2b2833f04d13e6e27c85bd0abe3e6a7d8c2ab05d13ebe18d831d0b463eb62a285f89f5718fc39486289f530f5426b4fa78bd215dc1e785fb0b22131a7d2c56307aa17e42d084d69f4717a41a68165065208ac1894fa19f1e1b9a7cfc7411f3b1cec34542578122095a7cdc1dd0a113e6620584f09f2f06d42794f958bd217fc3a086070db60f342b08f950b2a131a7cac5e90af208a42fe853d0e821c1e39d87069f270aa418a4f918bd610a42634f8f8e7e1cf27c6c5c10bf13e2e26b85af063d061e04881869f13135c7c3c43f088200aa292c4dd09a1148e29180730a49) (q (ReplayFast.packedGroup 6 0x46261488582a30f15b48c2c5c90bf5460e2b685c920063f92843c5af22c2421c18f50698e8a1d0c81986e50a0e178c0eb9068a30316a41715179a2f21d128bfc2ab1f620b8c0ad81168de31bc4389510ba2161d0a8bec50721b2178a8bdc43109814366378872c8e3b40cc86c466b8cd61c720f1c26d04d2078c11b802aa2f31bdc2c15177a082141a8bacf8f0bf545ce7d085faa2e33fac2fd516f882613c2801cfeb0b0104ae012801f0256400a8b6c0c3031e06e28b5c1350d6703f407d85b08c5b1acc31646a1818e025430f86a1080a0e528b4c1f922cf15f41435165889603ac08644038a7e15241fe43fb8806150c1fd516387ee0fb42a95161856208fc18f515f82120c0c3438636a28b0ea41b7810b228a0e028aec159022d456e1419146a2b303240168145021e18d43109011000602528abc02d019a18128aac513090a0e8a8a9c0c9005a00fc075860f0c621f328a8c5450aa20ffa3e6c17b02151eee076816f02150e0e1e3852a83b7076c1c146458d6619123dac44b06de0e0234fc7cd0f760d1c3da462387021a7c311514f80de13028a6c3f30845452e0708420a293048400781f289b70f5426d45a78b3a169c236499b895a12ac4cd51478ace43228a2c69f0c71450e039806b084145062a1855104c944fe2b2913d8b8617e289dc20d006200fc0a09010a273088c86b5137829203ac23b8124a26b0fbc20d5133855e0c12898c027073d44be075810a85bf08740128fd305be07aa896c21103f544ae0848009012544a62438134a24f144c294512589260e7a891c06f0a59448603c80ab012a1874313511f86e60e3a88ec45b022d446e03484c0a23311741c751178102035405b51158b1e165c889cfe51f3e0c3a888c08301c20272887c21b03d144362858528a02f00ec80b510b8dca178a884c6190e55441e03e80aa9e170ecc1d78f0aa20b00bc01980311ae1440e1d98c2c9e2339dc78884ef1e1d44062db85b91481400e829849c8e03174480187010ae543fe3728742a1fb07240ef50fb84ba07a287ccb8d05862f3287bc5ef0b820e3c1fc50f59f4213d2879c15d20b143c611a831ca1df0acc18f50ed894e041c875c427089d43a606e80a0a1cf18c431e50e58af23f92685c1991a1542f621390bca1c7188431a50e1a00a192286fc5c91fcd43762e285b0a1b701a408b50d983ae141a86bc3c70a5943560ee85bd0a0d434e1a985fea1a30a9439150cf86aa15e4300508f8666423a866c23104d1432e118828aa19308c42a942c583ba0b12863c4290991415615590550631431620f84caa1871b1c3a050c18bb616c285fc537098d42f608f8479895211e285dc151026142e638085d6a16f0aac18d50b584820c72859c23b210142c637285e4a15f04e407d831aa027404c0dc50ad8c2618a2855c07300de130a854c55104d1429e1548310a14b055c09b50a380d601bc0e350a182be071c0358304a13f01b41c6509d80d2108a84dc165062142660a98130a12f01a42615095866e17e2849cfa109e542461df84c0a11f08d418f508d855616c2845c6c90dca1c8c22782bb0bc9422611a9080a10f090421b508581061ab2841c1e304c942061988318a0ff3e3c26385330bf5061e0b38186a0fb1b84264507b886611a283cc57d0a3541de0e781e6a0eb0dcc1cf40b1847a02c41455073842e07ea838cffd098d015e1c0869f00ad41be2da8504a0db1ac4395506b8dca1782834c2f705c5419e2da85e2a0cb088c29550638a960c72830c6750c21417e0ad8114a07b08ec18f502d9fa6045280ac1251f9718ec302429b85360a6403a44db89b610cc2684187836a061a7e3c6d909e5113622686cb0df53f0606d80ba9f2712b42784c6f81ca071a3a4c42b0e7f0f34263473d89c20e3a39dc3cf098d1ce636486dc8e6f16dc25685e08e63059c1e684ca8e5f08bc18b472981b202ea393c4a90bc111ce2f684728e4b00ec7e34603879a180a0dec16f03791c7e01c8fca8d7300d435c4719868e3f0238bc17d18dd1c3e01f902c8ae713ec2b9470d8bd240f2385c5eb20291bfe1a1873c8bff17a42ff411b806a046a282c4f90a09042601781088a1b13ec28641e1806207820efc03103bd0e060198380870700cc1c14097805a025a049c02d012502560168094824b00fc0924123807e048a093c03f024d048601f8120821b00bc08640a9807a02a2056c03d015902ae01e80aa815f00f405741f5808207d20fbc04103ed07ce02081f2821f00bc087410b805e042a37ac5ed1f250e5e0218396872b010c1ca46678e76199a325c73b0c951ade39d86b68d8f1cec36346f18e761bd230cc73f0c311ac639f86fe80271c3c00946a98e1e1aa2330c70f0cc1196e387865a8c431c3c31046738e1e19ca315c70f0c551a9e39486a68cbf1ca432f463f8e5218fa319c7290c651a8639486b08cff1a8433f466b8d4219aa365c6f10d951af637886bc8c9f1bc432747098e321c2a37bc7190e2d1b96398872e8cf71cc433d46c98e621b22355c7310ded1a7e34f86aa8daf1a7c36b46b38d3e1aca34ec6e50d391a6e372869a8ceb1b9433a46638dca198a352c7390d491a5639c86948cbb1cdc32e459b8e4e166a36dc7250b35186638f859a8a7b1c3429e46178e1214f202bc61900ad184630b80568c1f184402b46058c1e015a009c6050025) (ReplayFast.packedGroup 6 0x9ae2b2833f0a9e09ac134821923ea039c5ed4c19807200d41354bf598122f860b98ba697b72ffc5c0c33f23ea07f407382430b5a153c18f850118122e9c5c081eb179a0af443c830b182d2e0660485ad0a02167c15b82e3065e43ec34c8b670c421cf6064807b012507f627e873d03fa40045c081fd8aca167c19f85f903fa1cf45e885ad01ce0b942a3854f0a0209a413291eb03d60b84035806f0986219404e808105122e6a5e8c15d08b6130a39ec5650b3e0cfc2fc81fd01ce153c2d6850100da01c4039873d17a209a4132809d03d6007c88e82e497a30f1c5c0473d83fa0f1c03985650b3e0cfc073854f0b5a140439e82e503d609945c0c36917791cf627f85650b3e0cfc2fc81fd0e7a15341e183fd078e01cc07385ad0a02475417190fb17fe151c2a784fd0a0207fc1438b808e7b0efc34fc73d071907f619f85650b3e17e407381fd0d3e0da45e0469f8a9e16b428084ff0b3e09a413283f50d363f14172807303d507f607385650b3e0cfc2a385ab0a9e13f4280852317820da4134826501ba1a7c432846f013a056400f8081022a432c0f281fd17372ffc5c0c5ad0a9e0c7c6048bef182e2f7c5d3827105de474234fc5ad0a9e0cfc18f856504ca09a427e852301ce167c2fc850117360b940f582e100e6080c8a6869f17fe13f42918b8d09fa148c15f8c088d3f13f42918c39170213f42918bff0a9e151c14384fd0a46053c60d8bef182e2f7c61683b104e21a7c1778c18973715942a7833f04d2037401a826501ce167c2fc84fd0a02482c90781592406457415b8019003e07fc03a809d074e0fcc5cb854f0a8e0a1c90385ad063e2f6c6118bf317c22f445fa8b9b04e20bd48e8c30b1389308e0a1803f240e306c5f78bdf242230b260cc0d323a12f6e01f8bfd184630645ed8beb02824846069803305e64742907c15101ea045a5e0c4fd0a462ef25bbcbc116fa0af45bb4bc1857e0b045e0520b80de079482c40e781ce47d627e8522a3070fcc04e46d583921b52895d12b02fa05cc5b9512b96fa05bc5ce40e786ce039a5d8c0c901a22d825cfc6312255039e2b2833f0a9e039c1b282648d37118c1fa839081cf15942cf833f0bf2039c34d8b8387e610625c0c02f00662e0a34dc54f06ca09a2073c36501cd0e961d28b5f02f62df21d2c17d2415039e8ec82d7056e086c073833f09fa140412181ff177a481c6168bdf171a01040a2802f01a2307c8c183ab0d3618421d1c01700b20272073c5650b3e0cfc2fc854f01ce0e941b28265043f0b5c8ec40e78096153c27e84ff076e0e8c8a6826b04d200e410d80e7043e47d403a43a589fa140427f83a100e607fc1b284fd09fe0e841da83b9074e0e949038475177a48249028c2d171a30e4068802f028a1854309844b170219545cf8bb1032206ea906c0810171482e0bf8b50a41330b42778c38a40f2fbc1038bdea307460c604520580822f7a8c1c17d065d30ae61584ef18692ec65d8816f173d302e2ab918297032e042258c0aa407056482c52018c9e1a42368c1230da212ca8e6c151239947fe31280a8a3fb194431d8120a3b314048ec51fb8d1219da5fbcbfb17ee0f8c5ae51f9803e02728fbc13f024547d60aa91f38b4a16ac27e84ff0742127a8f8c4fd0a0207fa8f7c31523db14ec26651eb8a0208740f547398e72113a8f4c16923cf10ac264475189fe11641c7474f8e9e1d4403a474d8e961d3403a51e587de0ef41c651e3979a2e341608bfea3c3056c82c51df8e823e7418851dd97722d940b88ba4a29b03848a64267a0c20a5210fc16300ea087c10d8266a3b7038420d51d9843607aa8ebc4fd00e201bc29351d588b643ca8e9c3cf0995403e1dd900e8c2b185425951d18c221a1c33851cf8a7e1514145512982ae44a28e6c0f50229403e10b900e8a3314640ff448f891e125c2d851cb842a07fa8e4c0f502a204d28e3c1cb03cd471606f86aca38709dc76a51c182b2045228dc52120e6146a8dfc413081e277a70dce1b190e05d46b651bd997a3b141258f02a37712b48b9c5c922e613ca8dcc047008a06c27c3c8731f0e0c82439c5af10e53e1e2a8823f04823e1a858d0b10e8545d68ba872aa36f0f5426850558bb641528dac4fd0bb643728d5c46f07ea11b286ec43121b93e4e39585e48db31b647c951a5a1621baa8c9c02503f546368ce8580a05f055409b4ff98dee1602439c4d907b63fe2437c613205d21ae7f885510641214e19a88750b9215b442985fb0e861b942b685c910e2464c8d585e1095a21bc432886b234a4632432c4e11f19214e43a856d10e2464c2a285550ac61594435885310e6104c2c0908110c946962aa855b234a214a8d9c4dd1f1946c61ea8ff0a35f436428351a590e221d42b691a510d6104c2ac91ad8b0246ae38891a99f1e461a8d3d0d90bc1469643a856d0b9221c48c991a71f1a21bc43984ad0aae178439990330dee141c28285810b06075c1bc8409052246928d3c5c910e2464c270886f095a41b6806906ba0d61d0a286c5e120da143233cc6790e5946968a083f8a3473f9429a830ea34319ec3728723058e111c2f2519f8bc646763728714a337176c28d486590ca1c540ee86ab0a0d0f9628283e523331af437d42bb857618628cbc2a50c31465637584f0a32716d443951918ada463e2ac918d882616028c5c22b061d))) (q (q (ReplayFast.packedGroup 6 0xabc28c872486b704f40748025004e44dc31e863106b63be4910844303d60adc086435ba26e18f4318813d03b7076c8b242df827a00fc02a801f078a0f0477e8ef922ae1a8c64d41db856e07aa02ac0551de23c141068eab04123b54101802517c6076c28a82de83b70d6c0ed44b382c248521adc05506b60abc16dc2e50b4203fa0edc02500aa3bc41068eab040607aa02acf0500320054012801f05b610dc1018be303b6360402a8efb0776145c76a82051d5607ac89382ca83b704443574055804a0d6c6f1820309660adc3528eff08ee015477c81eb060a3aac038910d03b5015610182db08860d6c6f1805500a2013c1e086a51dfe0c14034815f1ce61b4c2778efd226a3c02259c10105b6110c1ad8de300a2080c074801f021a18bc31d84b31df2146477f921103161b5c182806902be02dc73992571a2d1b5e00c8015004a007c21b82af01fd14661e081630a3249aa31cd1b50a5112ce16d835b1bc6080c2598eff02c649ac1e385198d4a14a489991b485b70b6c6c08f05248e0adc28c8efb06b6378c01392211df212cc89c8efe85b73c1492382af040600945f180f905b648f42d88ed50a2b14540ff44b388ee01540289165089618bc31a86390c121aa436b926f096507060e08b9f0ca549ce1fa8f00a4c3007c35646af82b60c12352c1630609076e1b7805508ee0e5c35786310d4a076a923c2031e0a0c14038852c8a2f145c0ff513188ea0e7a28cd2750a32360489892608a33080c0128be302b63f4c182923d0a323b52898d2731dfe44c423a927506b6378c02a8051009e080c0138be31e0a488477c844b0da613bc77e8f0309163efc03491328da71b4c923513186b6378c028804f0406009c93b92470ca618c48988071076a0c1477c82b722c949de2778efd076e0e7a93ac35b040616842d19275060a056c07f5247838206fc0bd9247193549d62d0859d17c60b2c75582051daa403c782527382c60ee425f927188fe3c0a937c05504060dbc1ca83970702142c2058529078a3bf20edc05500a2459422581daa4db488477c526b82c649a61e384c0a4cf05d464d80dd24bf0fd404e51fd82c60f1c25f471fa3fa06e21adc2030e3e3bc40aa835aa4bb037404e525583463c0a38fc0f51b0238a4028820301d200940138be30412083476a8eab1e0a07fc28b85151df61acc17085c524423be438f807102ae054c77f8e73089605bc8a283df24a91c7e7828203004a082476a81ff0a2e3bec013820d1d562f8c28a86b305c217149108ef906de0adc28581fb01ea1c7c2888d8100aa0144074925d1dfe112c086862f0c120e5c23a81371e06069c865525d9e0a080c86b524982de39ca1adc30502aa3c1492e82b701ea360471480fd040603a400c801517c60d6c76a82051d560b2c2ed813724be492403a81c51ce50d6e15b80f51b0238a4028804f01d20d6c739816f021218c432981b903223bda1adc203004a3f740fd82b7003e0d6c93381a101ae02da933c26f01ea36047148051009e03a400f8d172196067462486290c6604240ba8c9b24cb0374356525d9e0a0adc07a8d8100aa014410180e9003e49742945263816e345a930c3671ce549260aa8051009e05bc08486310ca606e492484951e05497e02a805101d2007c92ec06d07760f141e383c11df63bf477f8ef90896043431a86a90f6a0f7c1f1925b813a326a92cc0fd004a0b2c0f552558292009c92a80e9021618c4329804f038213bc20c8efca4af063c71452558886112c1c58ef8a4a703341f18094a4a301ec04a524f87560e52818c13f031a40c4091524d8866135a925c6870c8549260c5818d026e378a923c18b0326491688b8d16a487020406a809ca48310cc269478d8f1e1e3403a523f8786130291ec209040a3bc416b8eaaa477005400c8074a473073c15a52379fa6045a165c2d9059616c25cfc61d173d48d601f818d202548ce1e1923181ca106a917c3c3245b11fc1cf522b87ea11641c5522980860dbc02b5227878a108a3ddc1450f75489604180850aa5488e01781c10ca619543188613000a042a910c3c1071d487e13b80a8a38f08448e340ab880a02aa0fec02f03f948760178149076607f290dc1a1222d486606a86aca42f10c42515215806a037403a521387520dbc1ca83810d4a1aba89fc341227d09ee13d827f0aa51a8e1d3806d0d461ed41ef809ca42311dc091520b8496025a34ac2090d2947ae1e0852c8da71b4c25951d1808218443438302a2db08341788302897701b425d4087810e09ec05c515d83763f640855075876a41d288ec0330762404281ac3bd07de118c1c54c4980fa02a238bc717189205cc6284bdb97b605fc0b98b529f8b07ac1324bbf88ee2e5a5bbcb77177e2fcc1618b7896db030c5b64c239f1e3f9a5f0c45b241d2e0615f814702111a6609e80eb02411a5617783028ce71bdc36f432f98360ebc616429da06a2f32135c00f03bd07f680886350215039e2b2833f0a9e090c07381fd23ea09ac14e826517022ffc0a58c0917de2e9c10780cf17c22e5c611832f0d321a543398653052a45b40dc826f16e2062c06a80810169308e15b82bf239a2e325f0c14b09fa03cc0c681b90ca218ec09082f306c62f7a5c0c33f17e90a7619f91f503fa2fd407391f517fe0a745c0426ba3ea07f419f826b17c22f6e5ce817116bd) (ReplayFast.packedGroup 6 0x9b60d181c683b70e7c1db81db1df907de64d81f5a4be3c020edc0d1025639ca0b1c18b038d04ae06680c71936345c0d291168217181407ec63b014b44c4091405381c2460a008cd810032014c0088145029239cc1368efe8023014c16c80fd014a3aac6c0802f00aa03a400c801500223bfc1e3826d1ce604ac03a84c1017e035407084751a2e3bf492b810b0e1e378c2438e291df601f41d590ad0155042e31e86310216110c261412b81d2055c0b18de31de20b0408486370d0e12fa008c05305b203f46c0805501d20054013812b021618bc31a865d0d52076c1ad83df24e63be41d8911d0f6a0e0477d801107763e8c80785291daa142c0fa81f704de0e5c73980c3241a345a1cbc15302be413a1adcd8101fa0b6402980270256076c8fc42df878a14b20edc05501d202fc070921d1df904ae221844b1df23c041e083f50715014e6c080fd05b2326c16f812b00a63bfc0a481db0a590b2e1cf8efa83b7015407483a7078a076c0fe405385b201540748019002a009c1e391191df2014c6f1813d059601d426080bf03fa0ea49388efa859704f402a8161072e39cc77d83a922a5014e1e382d900aa03a400c801502ae01d405f805303fa0ea477d84870981014e714807b002a0f1c00c815700ea014c0a281471ce63bc428c82cb01ae49ac77e8d1708ea121c77d836f0d4104ae6c08be3025604f40a481471bc63bfc77885150d6504ae64d82df01fa36040748019002a009c085865b017e032406680c11ce63bf468b83c50a3201d477f81530d463bec1ad812a8d47378c317863b01d2007c908818b016d04ae00f8019002a009c1cf80b7034a04aa32dcc9b05be03f40748d8105b2015401381fd074e196c1ef86d307621a8a369cd8101fa326c16f865b07be0b64074805503fa0e9c0138eff0da63be41c584591e011b4e01383a9075e1b4c77d46a3871a3be232dc0e9021618d4310809500f638a225fd16d1ded0d6e28983a085bf3604013844305be3bfc225926c85bf110c07e80a51d56360478083c705be378c0ab84be85bf04f41e3802f01d212cc73980c905be04241608ef102c6130a16fc03f078e0154013863520220e5c77d83a907563be477e83ef071503f66c080fd06b60b7c28bcc9b02ea38a2259c16109850b7e00f801901ba02741368eff089649cc77c426d878e12ca07ecd8106b6360407e80a51d560b7c714426384c6151413642df85be378c09e8055003e00640ba8c9b1e02485406e86ad013a0fcc933816102be090c1ef8efd1df23bfc7788f0b0582459431a865b0d52077c008838085bf0064714816f02ea39cc64d8153242903f603683a707760f141e383c11df63bf477f8ef902920b7c6f180fd06b7492471442df878e3bfc0a483c11df20eec77d836f078a3bf41d3806d01d2007c23b82df0c1218ec9278129a42210141ad40fd805e015400f8e2902ea326c90d809d1a2e0f7c88640a59b0200bc02a801f003202946f18e290d4603f473981530a2e3f24094817519363c0490a80dd243602741f992670776345c1ef8efd1df23bec886c0c724513f260a980270886488477c844b1dfe2e7e1e384c2825336040528de30a2e0b6407e8e7302a61a8c02a80e9003e006400a812903fa3be405f80751f460f1477d8efd228a03341ef925a8a2f2f8c0a481471dfe3bc492c8515891249aa16cc0250a2d04a60528de301fa39cc0a986a31b020154074801917c60b6480b8efb017e010c0fe40fd8d4602946f18e2901fa360402a8025004e05bc0948ef9078248841c68515088607ac1ef82b70b8a45648d58c9a825336040528de31c5205bc0a286a300aa03a400c8015004a3f245cf8efd078a01d40ab81291dfe112c28b81fd0192030c9228c9a8a2f010c0208efb0a2e3b525cfcfc90d4602946f18e291b0203448868eff02ae0f1c5cf510d81a205bc0a2805501d2007c22584ef03fa457401e835a9f9336040528de31c5205bc0a286a300aa03a4013806d00d202fc5cf8eff089607f40218efb224a3c0a5cfcd81014a378c714816f028a1a8c02a80e9173e110c0fe84c10086121c77d4b9f814a378c25fc4bf0e4b120c78146a3814a378c0138be3074e1a8c77d82d91df20ec477f86d7890e0e7a369cefd0c8b48bc781451982c2039491d43978776009c9168f0285b701a418242cb80d248540728c9b07c63bf2052c0a51df6047401281eb055e0b6c01281eb0776009c5f185290a260b2c21e839e85b30eec00f8019002a00940139221086e07ac15785c5224e16c2052cd81027a00fc017805501d2007c00c8015004a009c35182d91dfe029477c83c124420e34221843703d60adc2e2810d08da46ac31a83ef193640440edc0cd1df9029609e802f004a0dbc0ed8477007e0154074801f0c5e18d4304863b20220e5490880bf014a0d6e0c5926285b31a8c1ad8d81027a00fc0178055004a2f8c1e385151df20dbc36986050c1207ac28c82af05b23f242858645072d1b4e00c8015017e01d40b186af9de20bc477b46a3875a0ea477f85151df10d6e012835b03d518e61f98f0086b70abc6c0835b1dfe145477c836f078e04f40748be30a320b647e4850b0c72191623a84a08c730494322839685b30abc1e3801f0032005401291fd05b214a482990c08a330abc1e385c505ca18e49354515878e0094013922103d6)) (q (ReplayFast.packedGroup 6 0x3eb60a3915e9f47158c87b46a18baa1a827b8c13f22d90e0e07a90ba8447088c1c14f0b8a5e445277dc5d9217906f601781bc861f0aa418741258286049225fc147097d02ae06380aa9dab032c9054e7382864842091c3d902451f360a287cc9c530304890460982ae1822165c337059534de0b0923e821b0f5c0864c49843a47aa5f1c20521f921a62ab906e8e7b05c439e4865843243ea387c13d0e1d15ce2e885728dff17b437f411b82b2046a3dad1ff0cdd1d4642988688e4b020490c408781b2021a36bc3b5223d035606a920c8da70efc3a846a98ac62192353c1cb1fb50bae1da82ea8d4700e482d46a1868e1a4c7ef430f84560d1c1874487855e121a32dc169099519162ab8b2e8c73132c20f8fe48c13122409a45198766034c302446781c2028222bc45708ce16c2092c47701e6049228ac5db0a3d142e01f81430c2513ee11e828301110e060a78612800f00cc3538613000e0e0225fc2c1021d12ee29f854b04c9121e156802a8837072c896438b89c21062146c06d22350a16146854b05090d6e27d856b0c190b2e18c85c31f5909661188297239e09a20fbc4d509ae10e4276412b89fe0e3a094c5570a09048e21f84d6821b0264045c237011502960838d9e80fb34dc7bc84051ee1005609e912e8023004400a8efb014a378c2498f028023009c0088073002a0b2a02ac0270dad00560528de3002201bc039802717c600541d683a91dfe3be488c84c109121aca00ac01102560044035801f002a345c05b80a51bc6069c7814015814a378c00a8055018649547394055831602946f18e2900fa010c08680f51b0200bc02a86130c52487c77b4015814a378c07a8d811c5200540b78128802b02946f18e290086043407a8d81005e004402a81231ce6495c06186130c3e18a400a41299ce6048e8518010821b02946f180f51b020044037807302923bfc39284c0814b0294008807308ea01bc08684c11dfd04360528475002201cc01384770595042e03c810c814b042c052410d81820252052cefd014a0504778801104463c12052c03f002201ac02a80e9003e009c0528d8101ee03e47148129021a096409186410c7603f48ab81f71df10966008806b003e121a0b1c2590aa504ae76a82171e0904360638d17019a326c008806b003e1ab490682310d72087478240a5814a39cc09580a51ce600fc008806f00d604340b1870e821b18f4320863100aa03f477c801101d2009c782821d04463aac77882c12442110c08640a5814a38a20fac1c903e502960528efd0217450c00840a5807e04fc074818d23ee1904052863d0c3a00440398055004e034481884ef1dfe3c0407e8ef92456116464d835b071503f601983af20210296008806b00aa007c013816f02e2360464d8f0101ee03e40fa809d1df20fcc0198efd01a204a4808401580fa01ac03980ab1dfa106c1ef80950c72326a008c05501d2009c00880f51c52378c01f810b1ce6063409f80fd1dfa145468b80c3014a3bfc00a80e1193600b42858efb097647dc3209011075212fc77c44bb88ea12ec22d8f008a1703f477e80a51dfe009c32240a58a32042c73985151a2e030c07e8efd002203d46f1813f1c52063401f805501d2009c2858efb1e0240d477c911d0c820292285c10b1ce6145468b80c3002203d46f1813f1c52063401f805501d24844320911d0a163be228cc10b1ce6145468b80c301fa3bf400880f51bc604fc714818d007e015407483b707860ef477d8eff1df2484488e86408a2b03f477e80db0a2a326c31c92428a2b004407e8efd002a3bfc2858ef901ea378c0858e73027e38a40c6803f00aa03a401380c902e214540dd911d0c82048c908847524ee3bea00ac019002a05741e180748a2b142c77c8033002203d46f1810b1ce604fc01f80550caa195c309911d074e3bfc0ae923a8a1703f477e8011004e12fe81a8f0081fb03f4782444b877201d2055c07d015503f6013801101ee03e4094810b1ce6034407a8de3027e38a40c6803f00aa03a422586050c7603f40918efb08ea484477f815d24d1112e0088025004e00cc0188ef91d56488408881ea81fb0eec07480111c5203d46f1810b1ce6009c09f818d01f904a61d383ab1e0a04a477d41db82e200b4068813f246904a65f183af07663be40ed8efe8217004407c80f70032009c5f1815908963bf4094923b242a326c08583af07660eac7828ef91dfe3bec0edd11922aa16c2085ce2901ea378c06b8d17033201ec01680bf007e01540858efb015618a4780861302862f4477f410b9c5203d46f18199005a00fc02a80e9004e076c77f81430215076e5e88f00825304a477f83c71e0904a61d3806d08963bf4008815901ea378c01f8e2900aa007c0128027028604a477d83b51df200cc24384bf08ea3c0c0ed86050c4a071c0d28d171dee312413781fb00fa487c76a44bf806603d46f18143007e015407481230c8204ac8084129802203d46f1814300da112c77e8e2901d2007c094863b2422121e0c5819924c504a60948ef901ea378c0a183a700da00fc02a801f22ae07da094c0f51bc611dc0a183a700da03a400f836f090e182431d81290729121e01980f51bc6050c01f80550c0a04ae0958f02889700440ac8019002a039403a83c51e0900460088f04872f035c91d435b87be494216cc04310dd) (ReplayFast.packedGroup 6 0x4a2a8aed15d24d62a4a807d00f21bd430621c90c0a4d7457417685b70aae225c9358323067e0cf44b89287141d4a4e08382c8a4d74574931d211230d13461ea84df24be168426852118aae17242db844505720a8c50785c320d1457690882ed1e160c9c1a382a924153c2e17c8347055217242f691a31e164572908c2ed068e0aa493585c3067a498c92f90df0e8a1d043818f9d241649bc90884451696175c2b29119140149be194830ea4d74494527526385da0d1c15485c90bda110c2e1833d24be498c90885652416446493584a121be11143a184a9167549ae27e83470552176c21c85b1055a0abc86f84450e8220dc5008f9d24de08bc18b81651fe2252a88cc2972231498e176822b068e0aa4905832924ab15b43505211a24a26ca905c8dd224b111486f4efb84561a8237cd26b136d19b608386190cd91b3e2068ab085db2ac41768acb15ae498c8c342ed94be2b5c17686cf158a109c8c391250e851b3e52f8ad705da0d4c49391b115622a8c8c58ad285db2b5c52f85b721be1d143a187030dca1b3c56a92110a1e0bb494946cfa1be1d047fe920b21be1d0c37c874520663bec36746f98dca1be45624efba3622a8c8f78ad28d9f13f486f87430d9e17a452f85b7124e3bec56284390bb64954949c44515a549562cc8597054649542e185b0a24b1b3c3728479a24a0bc423c52919f1e4032947c693062d12a62db84a8a51b17b458d8a030af708bc2bd51ed82d247b418b528b9fd242fc3a1852f0e45469e8d3886898270464439c2b3063519b633b82c68953109c2548c130e4509e6336827890d71394439886a8e1b1c3420f8feea51315b47f750bf8bd617ec3a190bf0e81493e2db8427249d19a62ab829321aa19a48245287820e0a9c164c1dd21aa19f4164525f8ac6497a8fdc2a70456077418a91fb05914a16193832912c935b60ee832b1ad94a0e2e69282a2270d2c2bc822f22254a0e2db84270952186481352818aae15b43a282b90dee25944e0927f8526160a15cc5570b9216dc15c527d852643f215cc7450e86111481986e50a0e0ae42f1527b883e132293cc7230dba131a222c4f90b9217a42db87450e8640cc37284450e4548a62a8828aa01f1d047ce900e8af715ec1e5860c8a130f3c914444f8852041c2db82a702d20c9c22784cd0a7614dc28483148fdf1fbc09346db8aee17ea2efc2a7045e0c52227c2a70b6e1b7437186e10d9219ec810844f058e0c542ef85390db549de2ab8708a4eb084c15052738b3e1a8c1714a339466289a938c5f71e3149be2a883d907b630640154a33881a28ca936c09f010a135a7ebc4e51fad49ae5808b4d11be095c5285267807200dc1745263883e3e4292fc4df0bf142fe3918ffd217d166e2f4859a887f406c21f84d6a3471a348d1459b9e16166c391902123471d0c8d14f0b8a723c2a92dc0790182025a92cc3bf0985495e2d084a2a4ab28748688a5ea4172b2c7c88ab0887f10fc220920b0aa531b60c08c6ca4a30e7428d4fc79f8e431a36cc40f0db23e42891cb9f078e448a8cbc5cf232d493e2e691090df143262b280e7219149267a385f71eed491e37b86ec889b12b42db91ef089a40cc2c887330bc111362db837f089a47ba7fac29103ae3fd2922c3d507fd48fe2e78a62a47b489404f44d9855a136291ac4870b6148be0b5816511b548b60ba8c82a457041c3ed52298af61c22911c169228911162f0844510d1487e0b7844e8cc307cc3308640a2bb173c8ae5219879a0f9a8aec2a522b9143e2b585cb0a1d1146017803308a148462e585e2a3f301a48fc520d9fa6046281cc027005240e2905c23d047200aa1adc35b0e2147fe080844e8d971b2c36d46f98b6e1be2892c5b7224947f62b7919ea3df0dfc43451eba00a1a248f74727803e045a37cc5cd0e4d19ae33585848b27156c0ee91350a0e164c37c51a18aae160234ec69d0c85467e2068580a31715bc2ab837f081a460e43486f18de216028c0cf1d23c236828bec16f1c6d45e634684cd0a6e1c8a88dc16912914466118911b223245b63538264a2cb089c384515f8bda1b743718723204214e418b515d8b6e46828acc039006a098a23cc5cd08f144b61bf912ca1a3173c86851558122158412a4219843207a28a9cd831c5605d464e514588520f3c266500b8ade402a89cc6f70b0944de71b8e8102e232ba89ac55722f944ce1e684cca263489404e512f8c4a1462896c55710d21bc42c1512781be02821c7c3bf071d44962e684a90bc9448673b8d8702de38ba88fcd951c6e05d4657439d80960e7401546b18d621c4288dc26924860a1288cc2692486432a147c287203a0a3a88acfcf2056128a886c2b10641180e2f584290e4114f61e6853d0e12408436f8602a0e33fbc21590710e811c762da855721fa437c14887450e3a0992841c59d230140be11990829ff740cc37b85070492160a0a8c23b063104de817813702a20b9226ac3d509a913662d782af1ff6136287fd10b21bd43f62b6855722f2437a239c16b0c023f9c29a85330b2211ca87dc5bd1fbd43de2f48579045e0d2c384868f0dbe0c5c2cc84cca17b467c2c150bb8abe16f47ef90d921a942b6048832b190d416e04f80830639413e1a88fdf206b43fc86f5031854e0c9c84d500f854e0c948c54fdf85f2173c2f14fdb828a488a7e4c5a3211d)))) (q (q (ReplayFast.packedGroup 6 0xbb4256830f0c06173c2ab8ae50e661bdc58b899d8ade103c2c048b38686270a301c2ed0b9e0c3c15485b70bda22cc0b486030e5a1cda459c4ad085216dc3b388e084f307c413c85d690371b94207919482631acc0984817a31a1cda401ca530ecf13e48848ae48ebf1564805475b8ade103c8d045258a4a150c7c646d1965212ac590437386e60e322e2c56d0b0112a625e8411881213c21f0c1430da10dc62e2846908da0e247f4430f861e0d1c3af84430d5215b486f874520661bdc25483e10822302c434841300661d6c1b84411a31e22da1f0c4a907c20d1c86f87430dca15b4187875f0d52110c2e787690ece22d41e688dd0b6a43f487f8c0b15ca0bf417d80d3082241c430a44a98c720f861a3830f0ebe1aa425483e111aa22cc2098c0b11ad0f861a390df0e8a40cc187875f0d52110c25483e1102e302c43484130066200c1b8481787c20d1c86f87411f3a49bc3a384bd0e8a1aec187875f0d5212a457c89ad0ab2460458a89fb08e61bfa1f0c34721be1d047ce926f0e8a40cc2b6830f0ebe1aa425485ed13562bdc2b28559168213e460583e110d11d7e59a88170c721d7a3b1c2fd05f6404a3afc8c90ec61d7c1a388cb23be0f7c1b84639868e173c31c4817868e437c3a08f9d166a12a4463881710362ca4937899d1f2e44fc27183df16560dc61a390df0e8a40cc3a185cf055217b427c85b521fa43fc60588690e46034c17e82fb082a0dc402b4f97868e27d686f87430dca27d231cc2a902d21a2c31c4b3589520bb425685b70b9e0d1c86f8747097a0aa4892926b24c62c5251fc169200d27d659590fb147512a618784a9131310cc26e88219f1a150c26b464590d22b941bc84a508d112a618784a910423e94322490788264092322c347061e17b48ef92230c8a27d486f8747097a302c812894290430c3c7d2834721be1d047ce87450e0612a418785cf055217b48ef926f120e170c51f8645095626248c08821181627d6207841315bd2086410881f164a27d427285d721822cd2322d0df0e8a40cc2b68b2f15d619144cf84f9181621a42b283e187c2459438e4a3fa1be1d1c25e87411f3a1d0c37287450d762b945978aed134246047cb8a3e95cb16d42f04907868e437c3a08f9d23be49bc3a186e5061e173c1549255214e460448390fb064e28fe88989f4920f288c9438a3e895312a4176830f095a0d1c154912521be1d1c25e85b70b9e1d0c37285e505f2241c2e1925f15c93e5e2ac8413251613dc29d9210920f22147cb890689530c3c25485c324be4a04176528b882613dc0bf83e6a5030d1c86f8747097a0aa489284ad15cb13c4522c40f08262b92510c413144112a617684ad0b6e0d1c2e782a90bda437c89287430dca179417c9281145246c425084a914894a061a384ad21be45be3a384bd22dd49562e78b2f147a16d417c90fea4470ca491151df9192232c94388ae9313262494389a09ff716d47fd51a38e8e12f493151798aee46ea853c9a121f62582803c5ed0b6e10a48bc4639862e14d429d86389fd3044c03a4fdf8b6a15742834f9f879e196a4b2c23104c911ce205847292c716e47ef459b895613c2239c59b1f710c4e1898f9f08e5257e175846e8d431374920459b82e213d2187c323061e0cfc19e859b0b721a844b1843312bd166e19e833f06460d1c15485cf23461b942cd896312ca3fa43a08f9d214e43ec4308169135925961a3900e92c70d1c154922312c621540b4867ba3be437a2cdc3230b9e0d1c154859b084a468c372867b250213742e0895f05f20b1c2f28101200d257e26e833d067e0c8c1a39255045625944af8fa9081e10647af52878826302a940c323067a0cfc18786a1067e0c8c1a382a90b9e468c372830f068e403c87d89a08d4328b43508960a2bf457c2664f0b82d244ca350c22b0aee1a82187c2ed06460cfc19e8f0b095a0d1c86f87410e8e3e7425e830f12be498e20784f0a44708ac92a41398b6e0aa409c42db80d60b6a908c173062d482e2ed839b093147b62ed849ca2f3457c8bc91eca3371394860c4d909fa43028cbc57d2335439620688c096ff0ca48aa413985f2041c19382c681f703ec09c44458b6e0dfc8d342ed85da111419a8a970b922a4c2b692110bf51be6083832b1b4111161768fb5088a439452882a505f220f441d82ed066a16dc22189b711be304c083832b16fe36641638b7b0cee465c2148427168a2cf4435894f069e280c81e85a324be1be28aec069054111162228fb505d9111687284448c073ff421484cd0a6e180a222c2ed08860cd4609920b088a27044ab90bb140111162e78351088a4a0446e8a4f22ba26ca905c2ed23170cd4804515d820e0cac6cc50e585da27e619a90b682bf057c0e34719808e01140d446bda16627e2222c35121c90bb62228a97088a2d3435e842905da0aa42e784450bda16dc27c87230dba237c9118b1a8d7b11145a282ed055211142db8b4d11be13e42ab915d0e32137c58091ef0de61bec35e928d230226dc7f68b1aa303159488c515d86460cfc19e89b72526294238cc2ed088a110c5a688df1636462c580925f0b86294417c8327020e4602222c4451526111417685ed22ba2a2c2e48897089e283c19e9262888b0bb4154834721be11143a0856d22ba17242db8b410c0614e438c8169241549ae21482a90bda) (q (ReplayFast.packedGroup 6 0x30f281bd2730b5a167c94580e712ea08641af927f05c640dc5318325142940de54c92730b5a167c1719036a51747d493985470a9e13f4073897517de0a4c4e8828706c62f349459234a06f40dc50a528b9532039c19e897503ba2852917c4fd0a02084c0ff42e785ce1f6a88dd22f22362142940c21703fd49fe2a785ad06be0c7a93bc4fd0a46305a939c5ad06ba153c18f854706ca472c14391f517be30245f78c1704e227741858ba6a207440c61c51e589fe47928e5c4fd0a02472a938c4fd09fe0e82459c8b3143d49be5388aef02722aa281fd03f02f605c45b9526b8442415210cc50104312f0e5e28b5707c62f0a931c54d0a8213fc34f83ff071946ae8d5838c98072d7c60183e3180d40fe81f8b74a46b15042a78265246a2fba927c37908dd48d62cf85ad05c62ffc5e68c09057a09244b443f187e20e32915c45f24193eb61608fac963f15ac2b78b1ea447085c7ff5211882626da906c3bf025547be07a9050a3bf15342d5854109fe167c1de83bf07fe11b41c84ec3857e0b0476151d1902e46de1e184208ee348ac3b84669845219a28d3c0c9028a05ec0dc51a585da2cca267c3c3099d3e4e2e485b72006402c7c951a3886212e28d0c241017206a27b9cf7b1a7210147b9519d89be466e21c91b6a32b468c894c577230901561dc80552251180e2e58602a31f106c13151158b5244528c6d2711e51112e025844aa2df035c16d836aa2cb0cd492f85a3063d45562b285f8a293041c6da466d8bd610a42df866ca27b42d405a5125831e34ba610c565184144360838db2a21715642b882930cd64552884c5c30a9a0f6c91a50ef85261d7a875c4f924ed415627e85288e5f07a417146a383ba321a349d0ef023114862cc859106961a4c39742e78b8600e401b82e68a3b170c155926720a90eee35185210776147236ac92502722452282c0410da90df61be85048af713e42bd871123f926762e684ab133943662b8927e8af717b42bd50d580d602d2867c1650629430609c8a90a14f04e453d44f3a00613ca84dc36504bd425e1a989c69ddb1724776508b894a2b9281aca75061e2aba776d03515c907c60f88eeca0ff2af41878a80a0d30d2c87e41b7836e0612809d003185d402e802907e8db73e4420f86da94fb0c3c53e500795560c3c5395003895a0bb27fcc3cd20e13fa62528c2e9f730d541a88846985f172461791869f2f3d9c0cb8d38985f1d0c3728ae498531d0c37285c90e6d2b762bc8adc984b129c8754b3f84561bd256ec34b0c011426117850895ab1b1c3744acf8e8a433a1ddc3bb043a14b2563c48309412b062e4910b230d2ad654c813915b5260e2b7857113dd24a6451813911290ae615c918691532b5456e898315822b1c494856d115246ea553d16f230d22a60da88a89307260c5538b3f1f162b3a4c1cb3f159e1374563892915aa22a40da83df0826156427a86ed0d761bdc55a841920320f2c2b78fb90ebe30a461289830e12023414882271f65302e3779230969f15b4801900c967f2b742e48ad5167e2a9c1e6856d18152cfe56a8ac7125222a40da816709c21aa41b08e1495b3184c3148b38958f2b545638f8f230e2b72563cad9158e1cac56e85c909562d3a56ccad515b22b7239ccf91020e10a439c4ad9956a2cfc2e485fb0e823ff46178acf1f222b042188f97154e13842e087430dca1d14819864515b13e5e2e483cf181530be55a8b3f0b9217ec3a384bd0e8a1aec8d88aa71152102c80c84f1130612b42b28ac118430cfc8d94c0b8ab2104c2fd87450e821d1c35d8ffd097a0f9c26584f502e222a25a7cae515b12cfe2b68adc8dab081436a465f8c7e197c8a44b3980f202a212dc25b238d2cd60bb8e269657176c9064647813e090418f416d803e01a408a40138026191c0b641fd88561cea087cfd9021d03ae07581fc96430f343844313869a0c4a58ec5ad24e508fe11f910c947f157c86a49658b6a41a2420c5b92115200e01891d08e6b0a5c4b2470b80d614b229cc5651f1911e6193832912d10fe636e86e30e46408429c8314827311e421383f9061e0bb425688d30272291c2e787350d9a2bd42228b3e8d9b137c29bc56315f111e6366844305da12b41fc84a108f213e41878b0508261064610447985da12b41fc8443094230bc26f853709f22104187847916923ff438546cd8bda0aa4927884088f312b42db85cf0e5a179417c86cd061e0aa42f688030b860cf492f876711c22d2423c8a3e90830bb41fc830f0b9e0aa42f685b7095a1d9c59f47358852109c59c4603a3de436439b43f987f20bb430187351655205e03690968e6b173c2098559095a11141878951036a13dc58e86ed0ade3fe2301c5b70c060fe42e7830f05da12b409c8735102e28ac2228a52902f180c2e7830f05da170c5908b2b0ab2104c40b8841107e466c5a74b2b964216dc301830f05da12b439a8b04964316dc30185cf061e0bb42568b210e6b0c3c26f83d50ac61cd457cc33d22790fe61768603061e173c25685b715f2137c1ea856307f223824cec55715ca46744ce4b21888a206e572881b15d11cd62e783f9163a294c20782f90953469427843f9a34e2b941bc873509520fe257cc8b9088a23824fdc99d1189205e2b588168cf30aa41a2909a8c070c3c30189fb169104e62db85cf05f204e433c85e493f7) (ReplayFast.packedGroup 6 0x186e0568c1b0a16479490445298416083c5e6821f17fd149e00581f28a1747d461e446d808e4a2a164c5bd05910fc606780c916b50f8623b86148703053407fc14b17f903d60688b6c81e330e45df8c1e815b03d461e88bb015a03d460d836106ce0da42cf803b0a9e16b42a0850109fe03c4231869b0256480c13480730e5d03c62d6859f05ca03c45bb80ff171903c62a785410a0207ac0f690a301e209a207fcc0917de153c2a08265179a1c941248b6703022152056c0f5015a2dc207ac0ad183603d41c080fe878303cc1f0438189fe48842318b6e81ff306c05680f501fe0f0427f92210b56167c34f846c81ff1b4c5b740f598360f0493584ff071a22ec01d85470a9a153c2a0804501ae03d407f83810da605841ff901701e2020410b828701690e0660d88bb01ea03fc1e091ab24c503fe06b8045078249ac27f838d244215342a7854102b2118c80b83ff0e4a08741b0826481eb22ec06b8c1b07821082078c50109fe0114040802b0b5616b40d080fe815b306c31f80ad01ea03c21b8c557230503d660d80f509fa0bac2918c2d080a307a110c759061e1d5207ac371183503c627e82eb007613fc5d98405176a2eec1de91e507e204ac1c68b5507be00b4060810b0c3e18cc078922b176e0eb407a8b8f0a16080c82a8bbc81eb028c02391ee81e3110c2d5859f16ea11b400a80f1171d02b631f80ad183613f41758c1b01ea0f0427e85290146151c2a78221042e2f9c5ea828904e621b207ad271183d02b631f8c1b01ea186c0568c2d06e30ef45c240eb827a03aa056c3c1015a0304062837107e249ac5ad40ad89fe0f041c683df015a187c314810b06e2479407283f124d62d6c1c080af03162dca1c0c26f04e6488c5ac437189fe0f041c680a306e102b627f83c1071a0f7c01e80a3015a062c714838106e32d841fa83710eba4854110821716a62fa41398bd8815b028c45e8b65015a01e45a991e501ca2dca056c0a316ca22f427f83c1071a0f7c01e80ad0c4e187404a8b5307030fc431984ff2442110c1e084fd0a4e4194101821d16ba2d5c01884bf07022d449158b6296e70dc40e34b5389fe0f041c685470a9e2d841fa875d06e221b45a9921496cb0f0493548bd878249ac45e826f24462f3c13a8bd2917b09cc13b88bc87030eb41c048bd878213f48008be48c3713f427f8bb5077a0fc41c68b5507be01e406080950c361894056826f177a488c5d4827320022eaa07ac0f51177306c5dc84ff177a0f0434f40f58726031c31f8c1b01ea037445d837118762d9445e81c706e2068c8488b7296cb16942d5847516ca062c0d1849f24562e225b2c371252922ee1fa88ad0826230207ac63f0a9a028c2048c1b0eba00ec2a0905101ea22ec1ff8b649177306c1c980a30eba00ec82880f5117616942d5859f0b5a415c073885d01d2031c01e86d316fa2d8c61a81530a02068c13690a301c607a45f5824b178d2df660d844302a613fc5be826d00da1a7a5bec85d118614045c5921d040607640f48bca9177169405185ab0b3e1d742d6803b20ae054c095920d117601b41368499117a30d425388c081eb0e4c2d285ab09fe48ac07a849f117a2dcc231812b072222ec46086ef07be129c0c58e2916c52dce618847717292d962d584ff0b3e0e441c683bf08d92d4e10b82888c7f306c31f8b53177213fc369869b23562ef25a9c4ff16aa40fc5dc846324422ef231fc0a3183613fc31f8b6516a62df45b9846302560e4490780a30dde06c426f84e696e72dcc5a94b7da4e21b4c01d85a50b564a3424f905101ea2dce1b08b7302ee05d45af4b7396a205e45be4b5396a6306c5b28ba116e606041b08b9c974313fc2319221174d2d96051803b09fa0bac5d0805f07820efc8ef905101d203d4039836923e2481c5b28ba4974315342a084ff071a0ffc5c2c0e508412d9601e8c1d16ca30c45ca802d01820eb40cc81431f9639ca1b8c03b0b5613fc038806f00b601a40b0812b06e20e3231fcc1b09fa0bac60d8b85252e306c06e863f07ea039c050463f9742037427f863f24560efc0b0838d04da071c602818b018e130423a8b89974a2e245ca91071f561c3a1b8c371247518fe94c8c0501ba2e94618863f187a46ac94dc159038d48ee2d5859f071211b40ac923b022918fe0c581a301562e5431480f30c7e39ca94cc4ff071a0f0461e529798364a5c61d86d3235630fa94bc4ff0d3630ea5d0c3f109fe2e845d18361180e05dc5c3869b184d30161f883f5184d2e8627e82eb080a2e165d084ff170a1a6c60e4b85970a05dc1b08c0487e313fc1de83f0a4e30ed4938529581ba071a8d5c5ab09fe167c1e091ab24414a362d285ab008e012c24f528b81ea3fca393c7270d5949de18582f5111549ce2d285ab09d6139c0d3849e9fff0f142104af187e6119a342c59f06c217e21bec9a501222bc20f0c3c317a1077e109827d1ffd03c60ab84830981024e03d80cb012503be1278854801f1cb42f040058caa1a1432986590c62051c017820d058212fc0848303000a003c07880ef0b9e16dc30981df03c218642af86f306f9306e8fa8c1a8137020404d523597fe2f3415e8c0896d3030c0678b68a06f039c81b927724e613f491a833d0a462c7493fcbff05de2f7a91ac50101ce07b481b927724e613f42918bff05de2f7c91792350bee))) (q (q (ReplayFast.packedGroup 6 0xa4429682bb0b9242f4078c2bd01e10e560ef87c903ba0aee0ef87c90aae16f427c85e9006e00e401d806500ce14b42e491350a0e35e476686f308920aea1c8c23518310ce601b80390b860cc47d842d98ada160a075c03f01d50b4e8198a3e83bf0ce416c82d303be17a42e483950f421e7c3d385b707221e9421486650f2a170c19e92670546400c3b34665872a1e841c887a50852077c3cb82f91f250e462b1803500760e4232acf8f22510e461ea84df08010ce616c839105a6201440f86550fb2077c031806100ca019c3f5833905f208ec8b2882f0cc310a47c94655a1660ce21c8c1df05a60e4432a86612026077a330c5b5006e00e43eb825f05ee2b0232ac39105a600dc01c86611ada041c32a87e48cc30b4c3b0839103ba0adc169806300ca0c1403180370072019c26190031aea3b0415f8eb88723077c19a866107221d5c18787528cc30cd419e81df03ba19821c8c335067a077c1c886618fa60c3c3e84391866a0b4c032806707221fd4083852d006e00e46bc439183be0c3c3ef83230b6a19941c885f7006a00e464781751c390e4601b80390722198440c4665854e16d42af92928cc3137c6bb42d985b20e54330837f00c600dc01c803b00ca19943cb81390f3642cc19a83050f2a0be46c78eb505863c5a332c66103be199434287d104ae1d4a342c37f006a00ec03280670d091996330837f03be00d401d806500ce1994342c33d0d091996330813906fe077c03180350076019403383050cca1f4c19a86858a5a15b48968ccb049a3d02332c03900760be433242d98cc2018c03287eb067242cc16c83050fb21e9c17c876d006e00d40488107189d19960ee8eb48cc30b4c0ef87e5061e1fd485987d70cab077c18787f5103e0b6485d87a08c6f15b47fc42d38c6e0b9c3ef81df061e1fc485987d505f20b4c2da8ac08c7f00fc80a46378c6e18fc236882c8c7f0b4c0ef86371fd2077c406803700760f342bb907110521704822463783be18bc16946339f323e84894462f8aba15b431746318b224032317c41323590b4e17381df00c6018401b803900ca019c40288350846104c3f5830f0ff242cc3ec830505f23adc6c882c3066a3c620efc2d303be0b9c403461b80c600dc01d80670c350b9e03180370076019c2e084e10c35077e03280670a5a077c15b8063006e00e403287ed060a0be475d8d9705863c842fb8f3283bf0194033852d0c5e0b4c41f85b50ab20f7c03080350fb60b9c39990330dee3f7c19e883b0846077c2098cd30f5a092c2c3462f8b9e1fb2173c7db0b8600dc01d85e10bc6129417b846f0b5e0b9a313d08b08dd186e235917b08e111b6219803700761704236460f89f240a22d9c1dd215914361268eae88db13742384455833237521f8ce67058639ea1e2ce111a16373a1dacd65245a38521cac33f03bd0e46195816923f50b4e8c582d2870331446ae81711a950dce0a58d9286df208c03180670bee130c8018771006e36ca1acc24f0f290ce63f581390ff10b6619c81de85a71fb441181390ff50a762da850c844713e430686652091077e11885651831070606c9274837b036c7e841bb876a0dca0aac273052904ce87985c3246d04ae0c6813f0e3d042622a84610b6103d617688c88137227c07a88ab0b8621e42d985c922521d0c372809b0bc903d680185c1114103c61608da481370be444540778a821a12027c5a50b56127c1db91f2809b032403b804d176204ac5b3404d80ee0344026854f0b5a13f4280859f006a219402780f501362f14022808103be301c7f98bd901d230b45d1831f021211b407882e9170e303c31b82c30616064434381bd11fe1a540d38bfb044630aa084c0d1009e2e4c03b80f503be2f6404d8c070a9e16b45d1831f02e649dc60740f1980e00d4236912b170e0b0c084404f8186013c03b812b16e1013e03b8081017e02e413780f1008a00d47f980e903be04ac2808865009a013c5cb8bdf174e2f3460b846d171a05bc09981090c5e19740fa836524fd04ce5c6850110ca2f3416191e306b23022095c3c524d503c603b8081008a00d47f9850110ca03a402980f082170dbc1ca40f180ee077c026804f017e2f245ee8ba50392063405c826f182a0bd4056c661024101de06780d116d20fc45f4808100a62fb2028d1f5183601443698c3c80a347d4085807700a2013c10182d91836142c8f280ad0a0248245c680f123b207a415b82d3048630240be812b03822d9a095c2d900ee03c428088652396481a085c07705b2087c078d1cb053901de61c8c1b09fa0bac0568c1b0a16479461680d12412053488184ff183e010c1c08b67005a189c30786130c3a19540dd818b01e204ac1c8806d07be02540858077016e2dc2078c0ad029a306c28591e524120e045b38627185a03448818c1f008600b430986550376062c307863105b2110c2318615171a11d407887cd02aa03a40994381983e010c0568c1b0a16479461680d1029a440c27f869b07ea2e341c8802f088618ca16ccc1b0a16479488180ad09fe0e0430d82d9185a2d9c068869b07ea2e341c8838d005e110c1da8c1f008618ce30786310f762e9a30dc20309fa14045ff820903fe2f7a16cc61b015a03241c08c1b0a164794881862705b2110c2318fdb17190b6605680c9005a306c36b82d9183d189e0568171174d) (ReplayFast.packedGroup 6 0xc5e1548169062d1e56662824f1d951e462e0846e8bcf16d48d785e68f1f13c492385808f13480c8748c588f0f07140e180748d9717ac59043d387a60dda326c09f0142007c86d4649805a00cc6654427874616fc21386ca8b17480418a441d877a1072228c02d005e05a42c58451031116362cc831488a3193421486c908a1162e2c6858b005a00bc0b4818923d61922267c19b02820bc43a5924b0ce100d601a84ce8f0700d4884444b806a112a3c0c03524a11dfe01a8f868ee300d4435443f806a10fa1cec0350739136601a84d8890f00d424341e3806a078a3b6c035210d1d8601a9052853700d414d475d806a41423acc0351fed1d5e01a8f88886f00d421b4753806a3f0a015c035005501d601a807487c3050c1f0474d849a0924645474b828204822bac0d922dd09e62ba82788e5f157c7fd413382c204ca0aac0c502a904ae079812a8e3f16bc88a450580621412342c55723f9169e176907e8a1317ac28442c98abe0b22136c15304d914862bc8520875316d42d3420581da1a12085c3a90215070613e81c083eb08140fa46d18ada260a060c0c116711a7e2e1908c85c7170c17142e98b860ba2172c5c305c91a762e189648d2b082c40145938b72164a09bc5c3026d1a1e80186d0889f17ac227461f8b7243422dec5b52269169e2e490fe84b716e4827400d8b8645fa003c2dd04b5000e1f180070c3e0254001800d03bd0e8e2df90ec86ff461c8208868851f0a3c409878f0d3a20f2147c28f0d2a007402f83a30b7a1e2434f877f071a102c1bf87830d0e13b42d384a50c650dfe1bf8f6c8a2b012c024805d00be14b428a45bd851e0e8c20785bd07451b4e103906102a91b3e2ce85a1093d16f602285bc87470a3c00e805f0d3e0e343ff878100b601640e3875d074606d46418e9f07c63a5a34fc69507aa07da34ec045081e16f6699804b008a011c34e84050b7a380234ec04b008a011c70285bd833e16f22ddc30f0ef50a3e34a880f0d0e13b4176881d051e20dc00e805f071a3fa42d3c4390096011c83d859d093d0a3e21c880f0aee1e1c0258049002e011c34e849f0bb6169c3f488390b761d1438185d70d3e1f1c29f8545051d1a7e02d80590032005c9228115227e1ab234ec05b00ba016402f8fe920451a6e23b807c8d2b13ac34a46999c06101470346958d0e011402387811a72382c0cf8f668d0f012c0228f728d0b05dc5c0440188020ffc1de866581b6108230dc24d02f2024a099c6ef098104260ae8109026500160a380c902f600147ea4611805a0334308435782421a741ab45bd9eb634b42028f5e8af70ebc7b5453d89562b92236c56f0dee467a224d24b024d108e2098749200a1b9c2cd4395852e432c14286a709750e4615282f900710dbe0a181411e5d0d664a78917068e249a19cc4130d9d0b9e2b282c584c609a40e681ea815f031c20280ae84470bc434c41df80660f8c1d7805681e333846bd82771b05019e2a883fc80cb155c2bd40398b7a0b1201bc107095a36ca01ac035006e17dc2f8833d0c360dba01bc035107e16d42ab81df0f9615c403280670a5a00dc11187db00721eb41ca829106ca160c38a86ab0a0e01860788f210586365a01cc1df00c200e40328243052607741508eb0844700d441f85b50aae077c3e58571006e00e4173825f0f5a0bdc3f682930b9e42f2031c5eb0a7900ee2af8222806b0ce401d81df00c6018401a803900ca0d6418283910542108c19a84490f4e1f6414982f91de23aa41278c98889300ec2da84490526413c3ca444980760d4487e439186b20c3c01d83510aca0cfc8ac8c19052208d487e87f886b3112419a83590aca0e421acc449007615e419c85c900ca019c296833508da01840ef82a10fd600d401c85b50aae3ac485e8ca71e0a0af41ac446d85220e5401d82930f2d112603280670a5a172419c803b006e00e4224829105260e543d3879b0f2a16d41a582bb21fe0af415f8d788893172419c803b08920cfc23687f90fb20aec193876c88db0194033852d0b9200ec2bc80370b6a155c87e8583217a0d2c38a87d30d5603c428344498076077c0308065054211243d390690f35112603280670a5a00ec22487f90fb20d2c8074449807243f4758834b03ba1f4a19cc03b0af200dc01c833d05ce0ce412f82f70b92108c3f587970b6a155c14990bc884700ec1a8830f0f3649f43fc434185860b0465442bb854e444a01dc03b0576077c2b682e70f22108c19b83408847077c01d82e70f2215b415d85c3006e00e47d883418f663bec3dc42e7806e00e41a0909b22b10aee2e181df006e00e41918fb10f660c3c3dc403b83be1ec43e485e900c6018403280670ada155c15d87c1007607743c885650e9a0b9c19f81df00c2019c03280630e9a159423687c30f9213e43548c190f7a089c11a853d0f710b9e0ef8323064e306411a87b8807717240ef8061006e00d401c803b00ce0b9c19186a90f7a11246268d7107c6108c6b9444983be1f242de82bf22690b9e0ef80610072019403382e705420cfc2968ec685cf077c2b685e905ce1e441cac33f22b10b9e0ef803500720b9c35487bd215a1d2a173c1df08da1f0c3e4855709f2018c030806500ce0cd43dc874d045614f417387bc8577077c3d881df0f92155c2b685bd006e00d401c806500ce0e543c8833f04c6)) (q (ReplayFast.packedGroup 6 0x36420e0c291038223142b7875f07961c443068bf905de2f5a047c243011e32b464082ef018632540e08c4684a3161c09c88cd11be1dbc3b987750522158411582570e26199c12a8251011e075c1b2825f02260a6c1d384191d121d8c78c483b86d60bdc41d87150dca178c2da88e0907727ec46f4839826a06a2317c897067a226c41c900311221aa4446862f113120e68ca888e906b20d441c834d068a226a41cc851068e211a41bc83706920d14433483790860d0c423483585562124445835311551ece3d99128905f15f4864482da17217f2414c431096a11ba01ac04500690f061d990030781208e0a4814d029e356a410c5c3212911560c78454903f01bc8ae481b92c20a4c4df4819a512430c61245d98bb2226a386c56d0e191fa66a68e1102f631c23dcc0210fd116362c687b883a7074c0ff480d911a22e41a3889c900f0d0c44d480592e2047c4d24803a23624aa3fdced105823caa3fcce391aaa0b0470f47f5854e0aa450a47d588261f523f8c343069629c23dcc7b913091fb60ba81711abd1fae06580cf018a32040d28c468fd3007c15a47e5854a175485f47cd8092085c03a465f8d763ff425e865e839f073c0f6474d8e9a1f323e9c18102fe359a3cacda91e7233140c087948a1b46f42868249049e3292286c50d19211e566d48f391d961e543e947df95c62c5451885b313251f6e20689ec8fb3439445a47d786a21d423eac40d13291f1e65e8da302f63a321acc359069a1f1a33ec8db11460d1c44a4039807219f47cd47d3858621523e8c7a1140d0ce619c8aa3081e2a6a3e6cebf049632da3e5c24b1971018e19480628f9329dc1a38b1a8f8f2a5c1a28ad68f7325541a8896a8b1b16343dc4031806600c40168c888f871f0c56b8a970686280a3e1c7c313b20d4452f47c386960d1c4e7470d82d21c32056c16901591f062d782b5025e127a3decdc703263422031c22b0ac2018a3dcc975068625622c6c34b068e254a264cf9d1ffa05a432d84c90a7616323d9c747097a3eda39cc327057516fe2df87388f533af478a82c11b311d5e0da91ba8dfb21844b989b9061e260419a856d13661bf44d691850e8a1d0c3a087470d761b247fe84bd0cbe263c35489a1095a10a48dd90c70b6e487a32fc3cd0ab2104c32f84ca8dfb26cc4b989b90eae23bc0da90d30e8e12f437e84f48f070ab40f4475792e626e418789810baa1ea43b889f9134e259c4cb84ab0b720be4858912887b30f643c146fd881e265a37cc5b108d20de4028425386562612006c9f9001a094c50a400d84a6003419a86f913f22934528831b0b52108c52384130ab20f342f5887322c20c74113854b046a08ec120896913861e04149857114aa0d6c2c246f993f2173c19a8253001a293451585eb0d52290488084292006294c37e903d0df2270a37ec00d04a629342f582a30ecd1be657285570ece1ccc15186f7211e43644b4466d879a104c33646938b6a1aac37285070bc6075c17b82e28cff400c7e3466d82ce06d47dd84ca8cd719ac580840f15d119ae209840d1635179e5388413152d17966d182c11d89161e46f84131171157e908899089533c6479a82ef1dc50e4617c85cf0bc9095e2ac84130b0d094e7da800d0722095c5a488db0656094a12bc3910abe0a9425482f90b9e0cd4470832b04ae238415b8b37020e19b45bd91e117e1095e19a86a9169a2c142098257201228122dec1dd0b7912a61c881dd0952157e54c85e707220cd42af8a85152e1aa4538889b079a02442098a3f0cd346641f345e78b7e400c44d873914f50e464db8975137243ec39986f70eb62662129ca3f0dfa19fc1c88a90801b0cd4129800d0b2710cc410400d866a094c00685651f9217e2254c2f90b9e16f2006c00d0952233459b89a30656164c17c8a848953469419a8253001a0adc33485e7047640f434985a30bf2155437c84a88cd31ebc3ab45e79f4a179c334844d11c119a6083832b012236843268cba8bcf22e458289e9065619a2254c8e11136077417c85cf2006179a129c4dd04a6137c00683351f6a2ccc5778413119a268c048832b20b60c6620c8cb684af08a4885425389be094c582825305da400c0068a990b9e0be42df84130951094e26f82531172113446f425389be094c5808a710b9e400c40d42539f6a094a094c6f10251094e0068257136e13743dc400d8f6a1ecc8d284130ab21ef452090b313ee003446685710632075c4d1809104520a4c33582528f7b1ecc3da91a5089a238418c87b30f6a4694209900313f225a427886ed0d76406451b4319846a0cd43de831914a51ef63da87bd211229023dec7b5234a11343d947b9934611344dc47b5866a26223d9c3350f661ed44fc8a2a8f6b1b345288a4114a6155c8018629146d003619a887300191ece35484dd059628aa3d8d1390e891eb62b185650f5a119c2f98f488f5b17cc65d47a789ba44fa3d2c07121391cf6125873c8003092400047a191660d1c1a889bc800303141058275052a00043da412b819205c409540ed81da3eb23c7c2e3055a07ea092c03f024a0eb47e5465f89ea05c490c4473879a11cc26546298ade103c3c7452f8a6614bc93c46238a8615241f6922524b90f8e92983e30c4502b683e879a8017081c32f86290152002400580ac8f3f0bc4093479b8e8e437a3cbc47f09cd) (ReplayFast.packedGroup 6 0xbc470242c3858635fc15e8d6a93db060463949bf82ea05dc65d49bd9aae060463c49ad935a3704681819f1c9126b64de89ad19e526f60ce81991bf126e60b9816f1b4926ce0b88cce88db118446c43b588da0ed24d6c19b1a51269e6d78ccf02ea39624d0ce911ba2066c7094973828225ca033c54500cd256614591cf00cd191e155864692ab25544ac8cbb02e239024acc17312b1265e0c68e48932b30f42d84987930e39da4b2c96521ad26467228da502ea32fa4c7c2410171261e651817b1b0d1e0e3c182e48b0f458443985868f071e0c12f4983899e3c024c0c1771c29121e24382e492730d8c0e982e2858721ac16182bf1d5122ee41e88bb081a24e24b9c2f300151cce01f873288db410c6a9817118b50c266b0818119010bee23682fb061231b46a2496782fa05fc62b496580e6453a46cc109059e23624acc17f18e925567458c8302f238524a9cdd31d26066c70a492d9b0a05dc71648f7990205e470948ef948a2c64522840d15fd238e2a0854f04d1235e6ce816f1c791c862a190a8801f16e4390800e8fdf3a7c46b8e58827b1fbc09e48ad846e02e23ecc7d90826103c45648d982ba40b246bc16f1b5d07360e681ec919f155c46740bb89fa01ac10b80b7017615f404448cf8b6a46bc57248bd8ada2c7a41fc83f1ec521ae7558ef10582360241fcf2d05e2382241dca0b081e283a357c83b1bc90bd63578de284c3379c78a82f51db5058e13081628f771ee42d8445388a613fc1c64437805610dc1bb43f187e235646ad82bd1ab91d8e3b18fd90f75194641f86511b3a0b0475f483f8ca20afc15e8d728ca73c1c73a81911c59194675b8d9105863c6204ac02f006600b462a4093907e21aa004c6510ca618ec30e809323ee0024079809518f11cce021873281db35847488e7d1cd63744709820f01d904f609e8d3b0282356a45dc83d126522ce519886d881e2882105c20b1dea082c4364881808200fc6e544bf802a12fc6ec483f819e20fa435c83f01a6032c640410f821e3bd475882c11b1115ee1d5857a859b0b347918df905e63ba2166c2cd1bd20bbc6f042cd85e20bd476e419383260b3227fc4ff2071210e01f884290c300cc068886a878b00fc43042cd878a0b3467d819f1b7120d60c681951c9d1fbe0a2883485c304fc3f781b881d703ac75040ed85e203b2105c20b041e0b8475d486d85c221b2075c0eb07563a6a360c1cf03da14042d842e185c21b02436c20d1d6121ae1d7886e90c3010c0208dde9087010401e8cec87e30fc415f82c11cd11ffe209840f0ffd0dce411837287c70ebc1f1413d828e051409e8dcc83270b340c98197032a33a241fc83f0192034464f483f98f6033473a483d8826103c496483b9de60bc47834835829604fc69e410f9cf236240878ca6906335ec13b8ce08fab1f544c3480d8aa20dda3edcd611a9e06446d34089847a022414447179b221c5c6a1476fa37e1f6c4f24093812631ac1258dda8ecb176c1b1473d98ce376439e8dc08ec705140dc475f9efa13bc7c14733807a33c21f0c03f07c1043e0a2810f234d1c5e6a784cf1b4d1c3e138827519bd133e07984ce812731ac0498dc881d735a40758dd68e0f1304261847508861c3c873801480af00cc02b462d8a1a16321fec34706962732085c5410a9a0ff2055c405015618b408542d18b860b442d846c18d821c1c1038ede8e0f3bd4360c209041e3b6233ec2bf05863aca317c1b9106202a2225c44b078e41e2313c27b01a909ae10682f11ee21a04341863b0cb209ac0904223827a0bc411185ffa4960c0a2c3d0b5005515ae8e98b0a8aab1554486835111ed15561aa90968a7b172439b8c230e5511b617d817f0e2d11562ed849e87cb103c2098ae2870343148c2430d91b622542ea830711aa0cd41c087450e861c0c372830d110242cc3a885d711b20f94467853d11ad0f963b2851c870344a445f430da1f6235a184c17702f2312a17dd03b0701064e6df8e1103263402166c2cd033a06440cd8cea859b0f140c7818d19dd002e139800a855b0a6c22a818d19f10a6e70b84551a21070664c8d7f02ea389a001c3af000504a609481d7011e0a6c0e0830f02510a6e44c90df0b6a155c8bb412991360a6c2f985650b5214fc1dd85630aaa070409c82d10b5e168c466858711c2238c23885b50ad60de4094429b838204e42e782d1059a075c2d185f9119a13848d988b90b0e236c1e688e10ab216bc2d185b51fbe0f9481983790e66189a12ac5b704a310a429790be83830aac452888b0b9e023c19e88ab038217fa047c2ab011e0cf445282ab011e22ac44585cf230e07063a287430dee1b948c88737113a1aa4450408f867a18bc1a388df068621d43ba85ed106a0aac04781c110c60e5446288e1014606942b7840f09f2155c26c867d079e101c360870706120c3472141c18c5e0d1c09c88cd0d5218bc1a382ab101a156c04781b30b0e237c27a86ed08da2312047c62f068e04e446686a90c5e0d1c1a18875011e4604431408f855620343178347027223342e78835068621d42f6818b048608ac2b085871076449c128841906ca090c43a8775055a0a6c2b082430ede1dcc41a818b011e070412a429b85320e9c14d811303d2097a12ac2551cfa343464082fb05fa2b6212ac7631a3a32b4060824f0c4a3adc32882d1234e))))) (q (q (q (ReplayFast.packedGroup 6 0x1867228f211e0a37dc7638061099d27a66548d8b02ea38ca471cb4502d22b5a2a1c5430a920f54898483593d220d474a45ab895a2c1a2cfc59f0b56493c028410b80a20de408542d191c60b441314b7d805e00b462846f98b3e16b42d586f8934312ac58343418b5a0864174429b87e213bc328419b98a20d04643418d831a26820ccc19b1a5a37f40cc8e4c83370a6c683819b19ed2dee6d78f29057e3d225b9c4ad0956103c583461b895a12ac51c419f833e186c6fd81991a55186e0cd819d19e908167868f47199a395c6d682051e4d067e6828e4b033e370a102c20521c6186a4f4c83513d12dc66978e4f033237fa5b7c1430292053c69e4b6d9e06349c1398ee6832f09c410382668323065c0c89124832f393c0cb8d08906b2db441a8dc6831b2dbc0c8818d1bf12dbe72481951b812db60c8818d1bfd2d8e178874a8c6f234445a863711a9136626c82e48d3b1d0c372874520661a742d7864496c316d42b6918715821d1417b86f723120daa590caa316020c3c536481f903e0daa1acc35915ae249c1a98a5e95ab0d941714ac78b9a2cf2423cc2f0df91f2e4238ec10f963bfa4cbc9971a6927a670b819b1ba9265e69984ef1a1d26368c389538e8a236637b9190913f10cc7c5926c913701c444d483795b216c21a7c8370ea23ee41a7485790b20d1c42b48938ba61754449489b80d21082424c3d508311c2e036870a868b23c44ba834513091d7e3af8ea6908f211c650824f1d59211e126824919190d3e428834f11350ede01081e885130ef41db837683f307e414448459eca3d7c2778e92902f17248ba85e28ff726ac4d2863713191fc6256863289e32b5427847eba00612ac593436f96420dbc6e947db9d4a3dec2778f808f7b24ac48d813912891e067278da902ea33123bad09322511d9e550830f14d51d8e5a68ad3061e2a4a236c46d21e51cf65808091136d12de25b8d67190a05d470b470f861e245a383c8df0da7225c18788a48cf733446d881751cb518d631a86538ca609c413a8c408ca72d8c62246358a1605d4310c62104e209d467e46219a0209cc710450b8e1e35f41398ce489a727a43f88aa8896f12dc6aa817118b912de0bd816f18ed0ab646688ab0272226a14dc19d033e3712067c953019e06540c68e4c819f37140c88dfc8197033c73b80cb1905033e06780c9194507de7c78fa683b701441bc832f177a30b45b38ba703b62e5a002c35f000904f618789ce81db231444f830f111d03ae15687bd0535033639281b0800b17dc00240bb88b2496200ac4391f51001628580bb000a0d841ae85f10bea0cfc19e8335019a03ac2218439000a49342698fa90a920f6c24184811f9a106491e819311b20ed405b87d900d61f6c3299077002a03b431a86210e7a06544cb40eb800a02ec1b085f10bea0cfc19e8335019a12dc25a8439000a49342698fa90a92120420c88bb247a236407540cd8872033440b84d303ee2b1c8258192819b43cc8e884391f5222ec3f78130817700141b080cd0bea13ac7c2852321ae02ec09e446185da2502066c461000a0d8406685f1067a0d7433d84310da623642ed85228da713ac2388b1f189213ac426884b108a103c3fd8dae8cf7129487984eb163e03d442891951095118600284eb1f0904c64288849061e211a066d1d1019a00141b085f1096e18ac0c98489026103360028409019a129442688510b920f0e7de900c8213118408440cd86c20f0c8a584eb1629000e0668002853b172c14e44618b462d821b9c14506e5117606987ea8803156c86c4155840e05521ffc15925290fee2ac91fc87af0104369438f8b6a1d9a0efc0cd03bd0dd62ed878085c32c6c2068b0083730d3433d413d9f2e3a92002c35d0009010e19f80a0807b010c01e8d30800b00141b0810f867e1c945b44005800a04f41b08461021e142c46c413d800a0cf4879410f89022d6a004c859061e215a002c36100120014170844303160ed404987d91cb236bc3b18e9e81d70ed42418daf0e0e3812004c361000a10c417083fb08ba45445b48093076a0f7c25a8443031611d42fa8537067e0ffc1eb87751f0a120423f84830d8204f4075810f001206e2170c1cf0c562da2002c3610009073e1e18b84800b00140d6812d173e3e12002cb69031618ac2f88483090211ec1da85f5067e0cf41ba87d9000a309c2d84005876a1f6431584752246024c1da81cf1c0a3a9c00282e105e23ca21bac62b08020fec1ba838e800b00147484b698352120c0d74b658b3a495a4c3c5a7234918ae06d91b6800b369c6068c1119823c8c0028ec8821f261c08740c18c7a190430e862b24b60a4c0604b6384e6324a5b0c5ad11b110fe914843e8de31bc428347758a5a148c035821722ce02e2110c2210ee92d767f38feb05b12d6e19e91cd03592d6688b8b1496a714fc2a2828696a347240d54b398c1206aa44ac895061e228a4c0cb39130235940b98d5293032ce40be898096733684745816f1c812c860a5813f1bd52c7e7308db702de3a9258accd91cc205c4752412984be04a41724ad9a4720ad40ea826494f747340d44a7189ce3e2c20c40eb9d0603aa522d1710b0928ce2ab855b0df9288643989f902291e0e3c181ee83a300840e886b890d73ed4842831c897f45ac0d542c3858621aa00ac015097e37a24fdcf5f1e52) (q (ReplayFast.packedGroup 6 0xe464c484dd06c22e020fec5930072102c20884e7094212ac2e68c3703fa003457f82a7084e1b8a0fec4ab22521d0c3a086c90dca3ff41d1839103fa29fa208c039081612842c984ab094e003427884df088200dc2078f7708221bac3728391150913c620c840f09e23ddc56185f71645102e01c85e109ce164c25587b508321ac40068a65064e1fec2058f7b0bee3d2a3dac4e70d5213841b08f810087139c02146b1895646522f0c7b50866137461080391f1649b420c8593094e094c2f0840b1e923dec1b08a708bc3267458244a7807212ac8ca8592884f129c61984268ba72a741878a668b2700e435880390ba616e43ef85e10b9a10ac2628ab715ee0c9c2c947df8b72178400646b1946e12ac51a45d38ba600e435884e10d520d842558f8b09ce010c7c046b18ba61f7c01c84ab1072308426e843324da1ac4553877f8efe2a6a358c41915d2266433586b090732c5c5538ae28d63024466745d38fbe00e425089a11072174c2738b09155e30dc61986b0907328dc4688a188ba700e441c84df08822684250910d0ba5110608c84411f51174e58785d30b7241ac9444839907200e24d0c4a7134120e641c8ae915be16e4083881890731064250883908262cbc9448747097a166a597cab709562c8e1938f46907310642fb8413094213c44d08f768fbf0cd48b08b231f6a1aa40f6883913121f7a591c039001a2c8c30d8a35985e28d2591c335182600e425087d509ce2c2425391488fab0cd460984a122c23ed485a8fa503da027c20c82fb06ce0da43288b730f961f52278c4a709e12c661e7838095ff2b0c56884a70b7d2bde55b91e9162d13c627883a2872316e41c8468b8b921a2a50dc3290991283650d813914192a1e2dc856d230e1d143a1874120661b247fe8a3f150e2c922f0c5d3095610ac805872b0bc1094e23c825295a7172480590268d170cac11582a702d21a2c18a484190821d0a563ccd71b6a17dc0c08f508b2705a42c94a87895a10a4863921f23751ce639c8aba94d30cfc2684a6595a2108c5544a43948204e450a4839a1d220e232fc7450e82197c3a34a3d8aae1bc2513c56722c609a20b6c09f02da028250bce771c5e05c465149ef9d0245f46ca49d3835a47343f64839813e0284392801f00d220e21fccaa9142e295c12d89d280c70f34031832907f11ce639c89f0934b0c3c4b6499f861e29fa371ca41165a2c3c19386e28d6b1ad47f648ef8b2a3c2a468c30f14151b8e2e686e287f316241fc47fb8b9a2ba457e86e3145508e67428cb302e238ea0fcc23903f10fe62ca858f0b2e0fe23bfc30f14c91d2609c89d08d630a9c358473fa14e2c3a386c9ef061e2722007c2a7001d1be61878a688dc710ac0b4859303f91ac608392828c6f0d445ae44cd8bae1ac4200437d8d621602165c2ed147900e61be803911be23442b68637099a0b2a31bc03911be0df4386833501ea1aa431b44cd971a03d21fcc3f909990df6383803980720df400646a399b217dc65e45b38b82137483d437d807227e42d986e30b6600e47da8a43134a0cac19a91610d52416c59d81ed06fa1a8a2d9c77f0df21dfc3a480390ada0cd48b086a920b607b43fd85b308563fbc3a287411ffa40cc39f8a27147e2bfa2d9ca4915ee16cc5a0477f9f6a00e23a4c0390e1b3ed43da86f985da2a045978a3d2176267a371c2ed1645183e8dc877e8073261c01c8ad70c1e2b14565842b0ada461c3a08ffd0e92138429b8a1d0b721f9452f460f80722b5c21984dd158a174c2e091870e8a1d0c81986e50c8a2b4a2c9c2a70b720fe201cc03911de164c59e88e3168a10ac3078a51067a1aa458091330dc6408454b86ff140646044db8329167d183e2f68327054e16e41fc8f0b16021aa419f89b704560c54346860f16990fe62f683f88b2700e41878a8b0e1a2a1a0abc33f0a7100e62e0815709ba41ec1bc8c210df226dc1948a97055200e4528833d0b2500e654b89b705f200e45a646f98b82055c26e907b06f20c3c5438a7720ba1d1481988690ec516962d286f8937315bc58d48ef8b922b1a3e3c4e7163d12fe27387c682af12940ab88df185e2372146c3351f5d06ae0d5817302ee35a20d5cd5702fa38620abc8ef09ce055a0b0ce4513723a3a0abc16100871284146815700861aa429b833f035a06bc8e687250fd9010e14684a102ae010c5a8924316b62552021c98100861fb20abc5c108b613842fb82fb248612fc0ab81aa91df12841468161094a1a8426e89891f16406c926833f067a0f242a18b8b0fda17242b6900d239a1d140d486c3014630bc477840716312e3626e84e111aa3fe445a4b8b9f16227c538c66b14e22e0674f89b393663962236d1dd08d92ce68958bae92e700847ee828a8fdb0ed42fb82fa8fd316a48b54749958a2a8c3a48aca897f138404e80a12486007c0738b39097d12de58a845b096d17962f28f1e8fa71fa43f68c7f02de314a26ac4df09a91f1e3e387d3190a05f462e41619a6e0582170c0c512e509de13a82771dad02c67ee80b082c3058493482e080c3018479d452589ba1492170c361038a2e040b082e1201221cc18e8135048202e40d842e186c22e0425284a10d421aa41708b4d11ba2cec5a0870d15a50b8661782e11efd2e2671d8d9902ea32ca5c0cb8109cd2e1e6d58181198d2e0625083611311) (ReplayFast.packedGroup 6 0x2fcc06081410f3d099e0f68031083211d422a852304163cec79082671c7a49246f78f43029e0a6e178812484cf15ec18082f90c7e37da11cc037083211d411c832706721944496835723021b2211cc41913d22df41c8826908ba083c19c830105f210140b48a6b081a29d20fec41905ee0d9c17d86870202417c33588730b72172419c8327054e0b1c948867683370cac193825312f619844be412b9e3637c469182e11dc900ee7e98836801717dc005803b11360e2c82c403b801647548e68095035217cc35491e11826416408c836b00d2007c14880b9052e09f44c391c502161a1c13d83c900760416193832b05bd00ee06382390256041401d82f914b6298415c8a62807717b41158169033607f42b6803a820b1bf4082897b0572261212ec725052e03520cdc16903fa0d1c546412b9c1e13bc71f410582d2103c4c940c79cf638cc6548de704c204aa04ac6a92405002e005914307e60fbc17d8095034a068c0e2836706d2073c2108fbf1ffe0e9c399820b05ce1e0c16180610656031c16080c504ce04145b78c5902f23542005c19b07da0fdc00585ef0b360a6c193832b03560dac06f886b05be09741f8817302fa352415e8d46835700dc1b284bf09661c9406a9147097620bc10d830500e241940d544bfa2562f0214dc0370d522ce41e0836b097e037c435862716d206a4097848d092a261c2d8923905350f0659c80370d5211d40c583650966069c39280d51f6a08c441782650436261c18286a500e20f048328e8f09de05bc71f44b396d206a40968493091a125416d83050b6221ac10d87c10f72075435c400b833606940d180dd06ce0da443586a9130e002c0788651125a0d5c1ca86c886af0c9c20d82f5059a2712078c32b064e0b7c1ca861505ea0b0c20d80f1057e2cd217ac2c1083618840bb850a8583031c13a82178cfa35bc15e8d8c818f031c15f82bd19b9031e67f817719c5002e0d1819b06ce1aa42f78369034a062c0058e3d1b3a3cd46908def231a3bf40818105020e09d4178835702d229fa005c03701ba21ac4c381a3034a0fdc1fa8475031614441218395042e106c0058d811a2e3be46f182f51de200bc0818105018e0ebc17f863e8017210c069800b08a20b041d384af075e12cc79e44519a3e37b41708ee08583083c18082f9032e1f8c3ee84510fcd085e1218987220a0b0c3d4826501a608cc10b88430016083c1808197074e12bc25982c0832f099c0cb85e184ea344a10bc21703f5144606e81a3034a0fdc01b818b210a499401087b903da2ddc8b18fcd0a2217841428217842e0182288c2c301a6261c2bf851100160b0417c9003081e29ca005cd8b04c2041400545118a22018216fc2df12fd066e01b82fb034a068c0e1836706d217cc35480bb130e066c19381c10ca224b435882590d93471c14246b188360b3431a89c483830cac19382df04b2098c20d86150c6a454c0e082bf1061185620789d485bf103c4bc419b806e0bec0d181c3034a11d41c8826908ba066a05dc6a9063a0c6c03385a90b5e02ec36b849e84d338f46ce8175196d066e4f4819b01760e441078b7d05f20c0420286d705bd066e4c3839113d22e24033840304d20a2c2c682f90336106c31a840f1391066e0cd824b1c3510166a58dbd1c7e040c1d9863e85bf2df416f8d9f1a7e04946cd42df82ea041c6218cb5080a29ca0bdcd9d02f60b7a2cdc59b0c291a1e34388f702e605fc6394687996e38f40b882de8c37072c0e8429b85360b0230ac8d705bd0f066ce8d4b1a7e367c6ae84ef0781178614285e1046245b486545e1850a0374932908512e516ae1708ee28b37166c0b9817d1a9d166e70981771ac1164e32f901e8a2f40248d0831c82f705ec65b44f19d8636820b0c1ab02c113261d98614897f38cc6c5816f1cf5114e2e086a908a50f5e06283d68583367c1608ec083bf3a1c7448c7d1102077a253d1c31a2d11967218da302ea32f2213c4650745102e0ba8da08017346c6f3800b1db50e8e0ac902c8723145c6c042c58ace0b121c0c7db0bee3a3216fce9f0bee3a220fec40f162d07de20784f50dd21b9c7fe81f6808713243a040378072010c01b81fd05be28bc58385ab16262c442dc810708522b4a16fc043006e139c16f889b20b2450c2b7839107020e8c20583f3097e0da4173440b89423e046db8f530d0e1fac0bb8b18874700dc021889b20b207f427383910942102c1f983a3158d102e2508f810747186c34387eb150e266a1c0c5f706c21f1a16fc40f0ade12847bc86870fd60f3c8c383811ef61d1c2fb84bd1e9605cc27a4043806e0e4435484e109ce0d8402187db22860b7c7c2439183fa00dc20584e708323dec2fb8f4b07220e8c208c4f523521b9a1d1c1731cb50e460068a47064e2b2201bc03903fa0e4401b861b147228bc8ca800d141900de1c884a103fa0e8c58387d5155a16ac19384112492104c57084df088200da208c89b0832416426f80368747103c1c884a103fa0e8c26f8441051a00dc55c8a7d164d0e8e1c881fd08320e8c25687eb22521d1437b875b16490e8e0fe84a11eee17dc7a3832707463ed454f863315910e8e1d18e56872307f47c583910817103c2098ae087233e2c20c84dd184210cc936839083fb00e40fe8593081e166c3738f8f2252267452943a382f205dc0b987891d39))) (q (q (ReplayFast.packedGroup 6 0x3a418e880d0b0d03a656c80e8812b0d843548037086200448e685ef001611bc04a831b03e306ec7e74095838a0d843548011239a17bc01b843108de10740058095230203a2082c67b017704144594095838a0d843548011239a17bc01b843108de1074005836908ca00d41318c49012a1f0c5c34095812a19ea01ac1df0f01004600591b906c207140e180370022138c01a8587063602ec21d85a91f7e128a01ac00b038607141b380112406138c0d8836106d206cc4c381f1215600d45cf82e70f0619ec0fe806083e300dc4c3849b1f7e11940f8867b03fb04140bac40f02e9077e0ef858c83e33ecc36b806683bf0ca419587d08023002c0d88361038a0044804898f063900462f9800b06c21aa40e28369036200447d9911911590046008800b06c21aa491991d501d319ec06fc8b3020a119204ac0c110d9004601b800b06d20d842f981b10d5210c405185ef093612741c981bd0b52171c2ed831b03be118c8e08027004a148c06f8fb32232098c113820103ae004479d80e9012a39240bc8cc081d315b47f287450e0603a4193830f0ae6284a074c7011151025629185e71e72025419389c303e2295204ac8a904f22772008c02504020d9c1b4800b006e148c105836108ea1f0c32481fd0ada00441668f4d012a26ec1a58a06812b16e419383f914c21574378401180221e842098a08802300941008011064e104c1fc401181d2004404a820505f20982102c0d31bea3c7c0a0863e83fb07f41668f4d14c60c9c50a41fd89a6104c3e140df806e002c218849d0bb6126c29183610d5206f41d0807303fe07f41b0836703660b347a6803b01be049a0fec523116604147ab41df806e10c424e85db12be126a0a3ce7f028e052c6b141bf88361a9c7f041ab9d0a38ec0b78d9882570e042778f50811706c4097808b005502561d983af1e79021e015876107a5002e0438095248600dc20c85f7001622cc09581a9239a166a095c5ef0be617dc0fe4095810e04ac8e6809503521c9406a82970bee0dac35491e0812b0d8404a412b810e0fdc1f683f3001600dc2fb85ef0d520b2c0bd81b32256166c095848d092a20ec20785b1146e28c451682a30bd2175412a412b8d5205ec89581b302560dac31381a882f70b2c0ba840f09ea1ba43738ffd1f1e05ec7c881f7148105ee8c38a4c82570d9c2cd81ab0781021e0058037010e138c45985f708321a1c0d981a303860d9c1b480b323822884012812701be13f42ed842681bf13d43738f8f018e0b3494080de824f2944507830f1439037e27a86e71f1e20fc063ca152252282a059c12704d1021e005808706d20d7c17d91cd0352036428b86a90596416444d86871076103c51b830f1431021e2fb86a9010e002c165836b0366480c0d181750166073c095840f024d02ce01b800b0d52021c1b581b302ea07140d181a50596103c27a86ed0dee02cc7da900901bd02ce35482cb010e0dac0d98175081e480c05980c707de049e496871702ee27b2063c6a9010e0dac0d982cb018e10248a18fbf09ea049c3738591058a3e3c8068479143d031e354836b036605d490182cb00ce100c0638fb312b2103c102892d0e2e111c40d40b382560fbc0594175859628dc516856d237504ae4f48b8904d220ec1788d3f1b7a05d463141278d52021c1b5920303660b2c05980c70812450c7ff84f50dda0b1437b8a3301be465c45e858081bf28cc3688580818f1aa41b592030596019c2018fb312b2031c102892d095a206a063c83b081e1e8451b8a31015a2862059c0b322863ffc16281ef00c102ce5c4840304d225643d0883a810f0d9c8f082fa80770c9c195896a806305ec4b38308801700dc00584e3086217bc2fb803b06d200c492180df224e06a404e886b01ce12543dd403180760da41b280370016138c21885ef0be610642fb818b05f61a1c8e691d508c619ac0d480d9010e145c19c8327061e030413e827f01660a6406382ff060200c424884ff07ba154c068cbdb175d00c613e8431088611d422a9273078a09ec1ee802906da07ac0ef8523006203442bd90110cae19040df812709de37c201dc037001617bc2f985f70076490c095825306d6071492e90e910d6007c04180e704ca48e47e6425386ce2da2095c00b0076490c01b84e30bde17cc2fb812b03fa0daa11ccf191bde3bf42d58d20818319ac060833883fb138c21881c524ba43a443580830f7202140738197a232154c2d885db0afd04ae1b384b3035247342cf403b806e002c27184310be617dc01d84a50902120c3cb91d508b20bec0d2836702563ed48b0900910e60c740f6854b0aa20904161851b06ee00ac291820100c218d4195879282570bec0d98419032e0c9c09583392232098c358892c832f1064134866b0b721724836403b806e002c27184310bde17dc0fe803b06d621cc18d81a3238216a423781bb093d00ee00585f703fa00ec1b540c18b920c9c15d876e807700dc00585f70bde138c21881fd0be610640d981a5034608e423180c1064e0ce409580e7223200ec131841b0bb60b344548a5f14ae298c2c98a5c82570cac193825312f225f40fb897e8183070c08a80f701d200940d181a50832062c008845d01821ccc22a82670486446410085230256082c7908451029e1f0c32484af032d030623a848b18022dac5c88b5f1806) (ReplayFast.packedGroup 6 0x9c1b4835f035a473417d4027801600dc7f88011004e0d84390836709ca183c2a485512362106426e9203130e119405d878103be0a2c14381a1238e015405940278022009c8ea87ec804f00dc00584e50c1e46c420c801109ba17dc3438081130d00968c0808a8023002c01b801101ba3fc42a685428023002c01b91b1248613940d7400b802200a41b08159144200dc08a80f706d2480c218800b00ee1aa47c685c10b62106429f85450bb6148c01281a50516022c7be4025801600441b080370052480c21885c102b2045407b80770b62176c291802502ae1aa47c68a2106ce0da40e2801f004e47340d981b101722d4c0ff8073071a11a425284191eaa00d405d89fb012900a60088361001600dc0178029090211ec146803d00160044014828d005e00dc0e781a50f2e0d841b48367038606cc23a818b0986261c0bd83bf16f603c479f8e411a4a02ac7a24029805e002c008836106ce071401b81cf00a6019c21884b50d52055c7c685c101421514238838d037600a490b81ed0b520c7c33d8105223e13c4459406780a6004401781cf00160d841b48367038a070c01b84c3173e42ac1dc8b650bf245542b180a103de0a34082806080a7004401781cf00160d841b48367036600dc09781a10c1211f41468085007b12d42e0845308e100be008836106d20d9c0e281b3001600dc23a91a3007a06940d1828d00ce261c0bd8b7b01e236847a78f1d1e023cdc6f9802f0292040c1d9820f01a6014a033c4191f7e158c36785f8807b00dc00591a3007a00dc04c8066807b00dc0058011038a0d84049846b013200f42fc91550a8a158c050831d01be269a04cc037001600440e2836101260da41b381b303420a34042c98702f602145bd409388323efc2b185f90b3a168424c408581e23d4a01ec59d0b42127201dccbb08163902008c00b006e004401d91cd007a18ac0d4403da39a29ec06d8fbf1136108408a9059077a10f424f859d08d100ee005803b076a260419f87248077004400583b501c2260401b81af0352123424a8fff067e0cd42f886ad0f722652008c00b002200ec4aa8981239a09740d4403b86be0046005801112aa00440058037007600f42f8815d23ba045407b8fcd13a501be7498171198500f601d91cd0022024c005803706ba17c419f8335007a10c42d2846913a644dc50b81a9041e0214248913706de01bc4228099014a13bc4d940a59c2a320c74c8dd3005a0a6a04cce5d010f33540b88ea2810b10c48e684571fa6127c81687b9056a0bac03481d522d202e2037c12705f225c45458a970d16297a01ec037130e1d7c82c806f00e214ac8eb8b2a8077004400583b48023002c01d8981007a046482c8027004a007c038806f00d2027400886ac807b1aa429c816c802345540f58010807700dc087800b006e062c1ae828d067e1c940d781a9092612348e684b9224200ec4f78987041e21143f7803d132e09d404284ef1b6605bc72e40859d32359475180af005e44ba029c2f10c7d00468a08fa280170044029800b13a5020609580811c2e05e464240538022002c029825d035d020609584ef02e6397a029c037002217dc005836b035e06b4392812d06ba0b6c18281af0436020435c823101a900ee1b98823028d00461b483610be6004401d83f323b64444029846700e6099401081ea807700441b081c510d6004401b800b06c217cc2f7808509c60fb41fa811b06d20d9c0d980c7008e04bc0d08987010e13f42ed803b01322b641ca85b1084a1d8423e823304ca289c0bd81cb0ad202940788327125a0bd44ea89d703ee2772052c0c1095a0292060c5b9018203345b687e5139503360ba84a91509030659685c90e7100ee08d81b324ca00840f6817b00761792043c0470182039c04c8ad9072a123c2bf85530466021a060c1b3018200ec0bd40c7806e002c1b085f30bde004404284e3038a033404c83ed0362031c41780b8818f002c0d8803706c217cc2f78011010a071427180cd01320da40d980c7094a065c05c823104ca075c0bd8327115204342e588ce832f00dc00583610be617bc0088085018e129427181b1038a261c066809901ce0fb40d985230172451c2b48f4d22e605d620780e98e7e2ada063c00b036200dc1b085f30bde004404281c506ce261c27180cd0132039c1f681b309360e4c05c80c722b6451c2b4817b064e22a4074829d021b2afc56685bf156503a607482cd095a296a074d003081e2aaa063c52300160d847ab408588621aa492e90e90042007c04180851f6a039c15a81968183148c7ab409589ee1b9c7c780c7064e295c531863314b1022e06088b280cf1b5c24d40558ca20cac193841312ed00d60939285065625fa008c36106d20d9c005803723720044097805509c600d48b08fb520120c742c3831b0eb207342a5824108760dd47f18523044a1e1c1c2828900cd00d601b801100aa138c0d091cd0bde17cc1b08369001602541f583ef011600d414291c708ca00ec286895d12c204e44ad403b80760be40cd408ba37204bc3ae8fb3021a08cc56c808b0ec2123c1e940358022473400580350022002c8e6836108c902560088055034247341b0836906ce06cc00584650cf6261c0e0817480ab00440d0800b237200dc097875d239a17bc2f9836106d210c435480950c1248cc22c80550b62)) (q (ReplayFast.packedGroup 6 0x32746328c4505c2324a0ddccab02f238d20d8c41b0f1d06be2b7860c8357224c2ec88d2833b359c673818f1aa903de88d88ab01ee2b420cdc19710ea201c45541978216222c1a58866832b47241724191933e2aea087c10f113905ee4d2897682df15c4875416d82ce05a4490416393ee1d244ee4161827225d205cc6ff0d1e1a4436586e111dd000e00180b882bf000c1d14109800604220acc00322610536001923c8297000c0b14089800602220a4c0030c45051e00184fa828b000c34f413780064892097c003246d04b600190dc8257000c35941258006458a091c0030aa5046e00185b0822f1b5449f410f861e2232085c3470fad018e0b48062820b248c18789128207107c7cf40ff93f2002a07dd035162d03e60c7840681ef059c40140f180061a7c81640ef91220c3c45040b192420c3c48840218142449c0359243013e028414280210161039e07381911c2e067468840e783223a52070c13f01c1039607d8136809f01c402740e38afa07e2068c0d1217d03860ca826a8187030c31740d18a6214ba029c143024901461d683e0809f01cc225404d86664462001c4fd0a4630f48fa8c3f009e0da407191f5009e16b4001805301ce0864578836505c630245e6923501de2d9a001c00301c647d4027805106f20cbc02980d101fe03845de922f02064814904804c81a30d940274053804a038c02785ad0a0203444328ad48007038c8fa804f00a6000c073821906822bc41b28b7710aa30245e6824f16cd000e02780e300a647d4028837909fa039c10c834101ca042c5de836516ee03c44418885110e21ec3018bf71786083400140e581ce0864029854f0b5a449c18f86a90209014e2d68501004a014c43282e881c70d7c027c0e301ee06cc0ac80f9081207840728c6f04da013c81b85c9007215b487a85fa81f3038c07391f50bee03dc06e850106ce042c087802503da48d407c410f81ce47d42fb80f706ce151c2a78b1d021d03760ac80dd21d21aa439340f781c647d408b80e715e217dc81b836b00a20bdc10f8bef181203dc37e856d179a140c40b411781c647d42fb80e7022e2f440ae845b17c201b43938bef0a52076a08bcbc117ea01445f78c2d18724824294814d0ed22182087c28709fa14041008b9a81c717dc07384fd0a46043c2d6850101c607b2087c54f0b5a15041748265004a2fbc6048bcd21f2092442a40e381c60b92026c05100660132086c1a10705000e0288c2d00062d9a082c3650b5a0ba45bb887910fe04e443b410397fe08245ef40ff8b5a475417180e7043103e643d8883082630b207bc249049a2d5a078c14502962de2026c04d10dd038e280910e81c3038407f8bb681c3053c0a68bac81a32f6c0688b5502f22e6206fc2d706d5033600c805b022d02ee05d890e818f0f1c24f40c18a26148a05dc91f061e24f205cc5c30fd1022e0b88c968103116c2504061889219c201bc33d004b022c03080b9004a05b43548036804b0094030808b0172020400581610e1602847d284ea8173009404590f081030374435406180c216b4012854f06410186012800b1f6a08fc05c86ef2146079c05d90090636428404085a30b520acc1d1909900c102ee1b080b9804a3ed4045900905f60c6c2d185a9056640b405ad05f103d01de03b82f105de31846dd81711b9501de03b82f3192639bc0b88e20814b15d489e408b866a0092040c0e3054101de6e78c6502e236fa034c5cf0b92246a029c3a516aa2ebc0c08b74804b002c03b802500d2473402980ab010202bc4c48fa520b204643d2801f0d0e022c80e8192810301a403b80b9004a0a7c14b807700d2014c00580ab239a262482c8119003e02d40c9889b0d0e3e9445d4069804a0da403b802500a60bec4c0806909be449a034c077004a014c17d8981052e3e945c180690b35014e1af802580ee002c02980a5012a00948f08f8b01010096052805300ee0b6c01280a106ba3e92012c0530176029403b835d130245342cd8fa5004902ee0388073060901a60058339116601a419381aa814b014c03b836706ba02948f084dd12a902961ae836705f501a645d83490edd014e03b800b014a428c0608fa500a60374874809d0aca00840418fc480a7029403b80690182002c3778fa52462031c06680bb00a609a205dc0bb1321033600590a305cd031e052800b0dde428c29640c186c2029603b800b09da01a43f6836b087217dc19f801524d9022e41e846080d301dc03483611312480a034c0c70182473403b800b06d60cfc2fb85f50be244dc50b808b0232416400f80f900d2135c82585510a920a2c052408b942e44dc0058123239a10cc926854907b62124276828f011611a4052843f213e412a052c0bd0326026414980a4818f01dc26f8f8b0881030603b80b9815e308419f8fa5023247e482c40af82da3e2c01b40ab81c64a6a052c8f505f223ca04cc8e711e20c3c472409581ba057a030c52d00a60182049c4132425022e240846c810b2474187890c8103417c00f82db013901de00584ea805300a42534067a1822b4201ec03d04c237b41798ee080ab1c344ea4053937a05dc0bc8c5e807b098417882ef1bb900de82c811900d2498201acf1d1c6e05e4657402f8b5e127a014c2710bc1009e78a84511ded0046839841b03a1002e01b800b1fae00dc00584e50022) (ReplayFast.packedGroup 6 0x27648c387450dee1d6c4ed4069801601a408b891111fa113c48541bb91fe0c3c47e40eb96b22c7c08080ea8323009453440f98ae208bc0dd407f8dee1aec2ac83e70b0a023414890cc802701fc117822d002503362078fbb1f3d02ce57780cd13c202cc85985d28167299c059892f14460be41a983a915d9033653380cd061e2a72066c0cd06620aac53385d50bfa1d0c57685570d250336511825b14cd02ce00588ae812715b41e781f7081e03e48e9407d965a064403ac9f9001a01d44f88a3b04b629fa03ac00d118e01d449f90b3001501d653f8353216627d202ec851009a212c894805d0e89017e2e1869c80bb1bdc3ad884e802f005c0e6405b802e161a02cc01709b1012e00b87868093005c2434047802e10da022c0170ee100be00b92148057005c0f14029802e1db2013c0170ec1007600b802a8037005c03a4019a3ce132c1e681c0802f086c13c801900361e140058275002e202c4158269067a01f489486a90a4a200432f88268037006c4098275002e024a00dc01904f2016c02f82690982005c13a804b008a011c207822503a9005e00b821b01fe00ba00bc21b006e006427380b300ba016406682a10436005c356802f003209e41348049008a011c00d81a903660d9c013802909ba094c2c682210eea0ca43fe401b8166017402c80cd0542086c00b86ad005e002c2e1801904f209a402d801b003a017c29b8255098207a41c687cb20f60882066c02f0092011414283690e3102ce0e3821b005e002c19d804700b20d9c1b482b7003209e41348275002e073c7d287a7013a03343ff80b2839f006427341c78e3200be02d821b00b2071c00c8275002e0a3c27485f709ba137c066809d05f5006613c802f039e016c02e805900be1e34127877d0ef6086c02580190a2a1e2c416877702a240f4012871e849f09e42dd402f805e1c620e7c21b006e00140e7402f80b6086c02c81c700160cf413f89f909ca01140d982790092005c023836906ce0a14135802f0d52027401482530f86093c0fb87ce805f016c10d8059038e002c19e805f005d09fe02d80592372071a13dc40904cd09e602d80590316071c0228047032509d602c805f084109b609884e8805f0334261802f05c909ae02d8059008e071c0c5804506d2009a134c039009909563d782550f31099e2b68a4484c31ec486f425d826213b212ac30f0f3907860a081e084a71f843df83430fe5093e41987f706961f12017c04b008e16a401742339852461a112c69b1edd024e025880f008e017402f88110a5a3834617837f1efe3dd48018477012501f6025804700b6017c261849b008a01f4110d0030956205210dc21b0441087e2ab8b6084370cd4006805b00b2017402f89f920121d3c3aa825b007908662bb8b188427330c6518271192d082e36f87450c62131a0ffc1b502ca0c9c70b83611c8507e61078582833b19b4568418d81ae4a6a098c4eb0862137409884b9000a2622098c98906c20e0c19a86a1131200dc7c5819d026203b420c840f031903d607a819d007207e40ff820589ca14920ffc1f90d5222d446088df040a07fc01e88a50696235430587450e823ff439d85950ab21422102c8c111be07fc01e88970bfa1d1437b81f90d5222d48778fb510bd07fe0fc90090e0d07f636f87451f4d07e619a8706833b07bc46f86d3009a029c46a819d0d5222d446f85c90b821dac3b6900910e20d3c8c387450e8640cc37281f90b9217cc7ca885f046a1c7446e419d91be0c8c18981fc814b0cd44fc9009014903ae0758383033905f670b8e4302fa05fc6aa8c770706445c075412b8256122485241fd866a22920f7c0a70d42029c26e84330b8207bc46f85c9230e1d143a190330dca07e632288dc83df029c01b8988809b245c026884d014e00944a7830f230e249c3a282ab21661c0c47d85d7129a46d4276404d814e253c0f783350a4a1aa44998917009a23b40fc90b3120a42ec4a541f9922e251c4a785c911f60d447ca404d814e0cd43548565046a01344a588fb06a21c720f7c94f0e1e249a0f3c3b322ad078610482f30c7d077e03d83e283b7002443141d58d3233e20e8c57106fa175a056c169015a1e6c2c885990dc2196c29d8533251d02a6312865d0a4e02a2095c12b205506c610981b0814f0bb405341cf808e411a053cb33014e25040e880a7128200e40e789f315020d442bc85d51fca1d1438181d5157a0cdc54081cf13e6207428e81da814f23240e789f306aa029c59481670af218043a08ffd0ad5076e2eb8b30814f029c0ea8abd0ac6137c4108335004a1342053caeb039e27cc2bc8b0b014e0f2c20684070d862b3a0e7c1cf1192002c4a08b3315020d4c92a41cf83aa42cc55e410389ca07540818b1b168a0f3c18381cf067a1aa446f8b0111c6132c36f86f70d0a2d32081c30f09ca076c5458a770206461a0edc3070da507561768b33060e169a0e8c00b1191073e00588de839b10e41ec8ff0839700dc73041c191622bd42e4856d0382262c806874520661bdc0e5893107d22a7c0e68a25147e2bca0e5caf50b9240343a286f70382262c458800b03962a7c0e6d0b30802278a0e5c6f915e9070657a8fb50df22a7a0ddc4f90e0900f643a8751061e219a014c1bb038205e47158dbf1a020b8471040278092009c01e87b6804f00a41b380268383)))) (q (q (ReplayFast.packedGroup 6 0xbbc037407780ee022c01d804112aa0b7408982d5226e083416782b7017e03fc90780d9014a021c0a783030d021a0c32e865903ea2f8c1af8a170496084a06cd1c9007502fe08e8037035901de01d804112aa0b5489b82dd0226083415b8383019e03fc072811e808300ec8e6812b12aa022c06780ff008203cc05f813b02ba056c043913700ee08243a5864106be4734067800b0ef2032c80884af009902fe01d91cd025603fc079808b0082033c4aa800b20b2045409680bf01b603645c08a17040e0d7489b814100ee04843bc86410c7603f428c808708be046a096c01f001602da095c03b0016063208fc03b198605c40c68e928117022c738411b9d2e05c466441139cda05c464740ff98d205c46e9408d811a31a2072c0f305e205042ff8b6281a73c4c2678f30811b05e46f9403b876a02341b0803b137e05e462d408d9aa631d4080808d030200ec1b083b4818731a46518c751986133c65740ab855e0b8a052c489025902561ef8418805f013407a802f004a00dc05290b701ca02540b28ac514be047c6f6817902ee05cc6328d4107fe373a04ac0f5005e00dc71d8095222e31c40bf81811c2206346a6409581ea00bc01b8025014a03942e180a7009a064c09980ab07fe0254172825f0b5e3944624846e815703d40178037004a02940728dbf009a064c099819f0286340471d80a718e200b40c08d4d0332044c055846318de38ac72389ad049a0ebc1eb88051c4209648c7402f809a03d406180d301fe039c85186ef02a600bc3c040ff809a030c07a91170fa6428c3778153072e4262069cb71222e1e02061c383106a4a6c06b8b70814b04c405340938aee101a03ad0f7069601d203ccadd0a4249ea019c6e50d56170c32285af0d25004e07a80d3002600cc46587f111c100ce226875b119a1954388401381a603d407f80d301ea1d6c3888f8f22521dcc2ac83cb014a1c4c35b83e70e3612f435f8ffd0ade0dc41bd803306f213e4314840709ea129425880790b66236c39d84cb012610bc0c78013018503fe47089532251034e06980ec81e30d2c149826081a723142e480a50ab23ed442e80bd007a42cc43e888f2176230a05ec29304cd02961ef87d880eb16542c4858f0b2e457a02dc90903ba23c2014c02900ea131405a8075014a016c27c84290bd6298c55b91450c3e1b7205ac8ab001603da052c0750052287a049c5eb079e06ba03ac30700ea024c00587bc81270c1c1564081854e0c94115831505a61a3a03ac307055a05ac02d91a5036a19fa02dca4100522b0c466800b064e251454286790d1a1b9487d4029898a006200ec1f30cc6184200cc0290aae003400c85c9201a1d1481986f70b6a141c7fa82d88033003400c801d00ea029c014805b00bb0f7c2ab84f90ada17a48c285b5185e0dfc3a28741158212c425790330dee3ff40fc85070b021d6c16c841700ba0f44404805680bb1c242638245085a1e8c02b405b814e02cc1e688d9041500a600c801d001a01d4053856d119646143a287410d863ff407f894301262c3200ec2ed0466003200cc00d0ada461c3a286f700323ed4519858080330cd48b0800d003a00a427480190a461aa47da8f57230e1d0c37287450dee17242b6830714660b64069805b0dfa09241268ed319b6191c0f6405b8dee1c0c81985b520de419c572872f0a0e00cc1d781f9029e0af419685050d2e143c3d5861280533ed400e80190bba00a419a805b086a051400685c1043e30bc1bf815f094a0de43c8401d80320cd4354800d003a3ed404080a500ba461c3a287030dee46443ad8ae72012073c4ef405d866a3ed402e800d0b920cd43548a33016a02f44da8a95052618da05ec5e9105a25c4536840104520f341ad40b5801a15b427c83350d5217a44ab89cf13ca42ec1e689c10556420434982270c2d02960528a8b13562d0c85d8a49105a1af2052ca33014a2bec547928723220d4438a89fd0d5642cc0e640a5838e02941f28a7503a227aa052c151001622fa040c01d1f6a0064014c6fd00520cd45a58a93099a280402ec151001603d200ec00d0ada00642e4801d0bf61d143a187030dca00a45a58a930bae258c50090b3149d00a600685c90ada17ec3a186e50e8a1bdc19a86a9232229bc581882d12c6279c8598a28803b155c2da800d0ada007400c85c90a46170419a8c2f0bf60dfc560874506f200cc1d886f7208a160416c838301a64584804820108ea04c47328e0d1dde03cc0f0401d866a00742d4831a803b1704218811b05660074275871e803b0cd48048431028a17047da86c108fe007401180bd1f6a170409584a5066a1aa4006905b005201741b484b6803b1704218811b05620cd415990b5003900a6286884680330cd400c85c10862176c08d82b3056200a485a839c80530ac42ed900920c6146a00cc3351f5e00644fc833522c213a47da83350d52416c2e080290636402418e80a5215e16a4159854b0a3641d402e80810f2203c48e080b480bb01741a78b7080330cd43548fb520b627e48b08443001a016c005836d0356402418d831d10a60c342d4854b0af2075428d85fb0032106427390750e8a1bdc0f1810b198a3d840ef8f5883c722644468685111d075637087472019073e2eb840112d907364d78a4b147e2d1a0e3c40f0ba22d3a040c08102660bea0e0c9dd13aa) (q (ReplayFast.packedGroup 6 0x1ca013c4e5004e0184039c77f0ece07dc590406180c2104c2084061803e040c8c386b51561009e272866b00b2009c27a86ed0dd21aec7fe8061156e266450d8b1680c33fb41e589b10cb6261202ccaa915d22bf40668b0080a30d843548367038604a4510801d803a0292013c10315ad007e4b8830f12fd00467058f671e623c4c001c2f102820182000c1a106d2000400881a306c20d9c05f8285007a002c4fc80bf038200f4005818b003e02fc001834713fe05a471282ef1c71000e4e681690006342200fc0590a4a483a001ce251c62390c103801e80030d84000841b0022068c1b481c3038a009c10081fb042a01440cd800b016e097c2d78073000602ac84182d109760dd42b2813680e7106c12f858d01ba1432028c31d10e6152c12083750269009e20d861b047e098c3164001802206840d18369038607140c5802700361f343a9821100a2002c12f920f06d20e5406e82b720121aa45c28f57000205e4185833919a1000670f8d09000238c2028c211072a40240288073011e02da039c089239a0b0c2f282491da5009e0d0839506d2473c80480110346070c0e2807306ce009c0058089239a01448e387f90bca1434185861b21d2421404d85f91fba0492028c85710c5009e03980031272473c2be80e30bb60e6c043803f004e1262008c3670021005e0e0813d14050046008800b06c2070c00b8002803f031405483290cde055200bc1a106d2007c00881a30196393c00589f9002e0a1402881c102d2273418789fe8197068c7b383610022002c2d482e5241e125c00f89f90342068c1b480cb019e3bdc71581791939033e142838b019e3d7402a40cf819e1884139865302f2347a067ce211dc205e464940cb86c2004400585a90bb6420c0a483610022002c172801f03420da414280dd0afe052a00fc01100160d8400f80cb0eca420a065c01f0022002c1b081a30196483c172825f0b5e0322065c1c3038a068c00f83610022002c21880c905c6032c3e68f68819710c403984b52416074a064c21108360d8c025803f2415007e1b081a303863c9479c801f0112000e0018194803f0adc15f91cd1b51004606483610342068c1b481c5003e0e5420d826300223da200fc1c503860da40d181a106c2032406583671e12033c66280a1003e04a490784e11ecd007e04491cd238e007a067cf39049a076a065c9f91f6a28840df886b0f2903260d081a306d20a14028803c81872a640568a110186298415380c9123222641938165037102b619e80c9123222642b68a93230e1d1c25e80ad14c20064366890714dd02b60da85c907d20d3437e80ad0aca2a348d991bb1505032644c80c900322a345308169043229e2061c8991526006419a802509a214940618a6e81930324544889900161b345378a9309562a9a064c4e523622264537800b067a2a4c29280c395061fc453c40bf84ee34541388d18816f085410882e2814b004c45c40978e6243840c3408d8852402c39587368117137412e92408093098c02481ea8113002c0364087847a02240a3828a80cf019c03e407b821e22e203bc5c900be461a038cf8b11b6006444a406d81ea21f444491290e8a1bdc3ad888480a744a47f5875a805f0d6401740519dd63c241398d2e809f0cfc8c04041a2ca006201fc06d009d003e2f6800e807717ac128403594c60ca44ba402d886212d41cd84548047170c41484b5071207c200fc2170f510076009810e800f001c88b80070e4a007419d800a803b001c00e801f1ece001c00e801f0046398200fc1a5003d008e003801d0016008c15b801f034a382c1b4836701a5007e00587252486159c00f40238e4a490c2b3921b003f260406a829701be1cd200ed117000f00d400381cb12a9001e00381a50081001e01d818d006a00ec1c18dc518ea38544aa8007056e0b7416a8e1d1c6e007400f8a1704960384726401f84fa1ca200ec0350076255400382d51c6e0b7470e82b718ea0e0c711801f1cba04240e48dc505e6083470a80c9027e00fc3158e59003a0eac1d78e551ca6121483a401f9b8a388c179820d18ea3854064813f007e00b400f8e591f8209bc0fa865d0c0a0e9c332401f839208341d9801d803a1a5413787291c5d001e01a8c751c2a03244aa803b005a014c011801f20be045408c8e3700e205742218e5d000e0e0c6e2813f007e199472c84ef0992014423a839f1ca9001e104820d041e388c70e80071c5d014e01a80b70e16398a020ce61006b00d41b0803b00820e0c0d38b14808300d41b08041010e0d74029806f806e3362020c041006a0d8401d835d226e01dc020803506c200ec07f806f06be032c50b815d01e6033c89b8b63099e190c32082b70cea002c08a807b04de0a0c14082950486471c2fa81130246013489d824b209a1054667407b803e43548c94053806a0d7c020803506c200ec07f803f226e050407980cf00de2d8c320863d0c3a01dc03d81710c76079c5c0808b022600b41788a1701963b5402983df037a3a62045c0db05ba001c8e380cb0486447404b8e9707be107203bc20d041e044c0038a16806b00ec4aa80d7021a00d4005929a806b0adc03b8041006a09f40d8407786ce2552020c07706ce00ec0208077021a022c15b8369006b00d404680c302f2260c79b408b86c201de020803b12aa022c16a913700ee) (ReplayFast.packedGroup 6 0x449c7874021800e003c20980150122090c1ef829304920084015803321d2119c05787ee806701bc65d402b804a090c2fb84dd0d46008e87484670c9a166a010c00f002a02441ef800d067a1eb48d9816304860042003c00d001e005401184130122090c1ef8021067a17dc1b08037001600ac00380e700b50086124824300420284233870b1e99008e20980910ac2095c38986b70cce48641f38ad10a762dfa010c1d704921d3465f870b244d00560118015004100b62ac802c802b308400783df001a013c00a402d8b6a28f47ef85330cd100ae5a4866d12a100562ac801516922b6c0618a0502d208bc2b880b8802b104c2ac801514c62a444e885eb079a03e200ac4130ab21b442c087130e363ff47ce86b7097a00b401589ff002a0152016cab708e62b42015c065045e0d0c18b80fa8043003c010833d00461594209800d005a00ac2da844d158628f40eb873513ee0194587402d8ade03a2015cab5166d008e0068985004605844d14023801a2614010833d131226c44cc80150df900860078413001a002c01188f1004219b404589b08047002c00680230f7a003400780230052290c00781b50aca0cfc2099025064e0a9c0b286ed0dd23e7432585df219e061429a853b020e01fc4fb40299586113456d40238aca0cfc005800f001a46cc07b8023033a24aa011c00b08260f7c0118949149a06d41938e0f181638f2011c00b08260f7c3368909064e008a010c00b130a268c4b488f108f2400c08381b502ca061427b864b0dd1003e00780211609008e20c8e3c8043008400780230052238435484e102d2072a014c00f00422cdc09c80c28047158c01184e115f201c4012800b09b625245a281ff1499008e00682ad166e009c8604021801e003456d400f801a003c554800d00422b442f58ad700460cf43548ac3200610a491f803480472b4445580b5005200942708e608043003436684df00422b248cd8025115500862e6800d0d9a287c56b84ab119e07744c281911155003e00788b9004228ac0058937160200940ff4021801e003419e802115fa26249374021801e22e45808ae9002b3e7c339875a801f158c00680150b821384354815715f20c8c1af8021098a008c0078431000a12e423487f502020de443486f30df61a24327802b00da0b24431402b8fea05a40058311062a38bc0c482470689008e07a89b711c60204528402180e2009426d80211361003e00784ab11a626a452381690101003e26284f90046002c04488d3035610ac0074023a23613a472f89651cc9005600a802d004600a419e80a7001a0ab40158032806b16d439b838f119e1cb415181d70d8e47fc174403382d200a42ab85ed0b6a13e441289a3150a08ac19482a90b9e1bd4347868d0d2240cc37287230c9e21a428385e315ca10b41d881d703b20bdc17e825f00ae04040db402d802a008c014833d014e14dc2ab85630b6a13e400682ad02d200b4542803313ee1bfc347850901d100ce11882970e6a433409281d702ea15a451e402d80460034053802b8db203a200ac00d0d9a00540158191055900ae0138862802b0f5426f86cd0bda16d427c802700da0a9c51f86f309ae005421281ab0c31009e366802509a9008e860807c8043236c0058a4d2236020200fc2fb07e6166a008c0210631000e1b08001001600440018fa500371aa407682ad01de172436d892880230004005801d0007011400c40018366004405389f900361b340008003003e02cc8bc877e803f1ecc539844d0159000e9378a85089a030a000c011014e006c366841909ca0adc1b3847500020da40c5801f081e1abc7958e0700063d8200fc0a713f21b34074877f061e2aac2268ab2803706cc00889f90036029c45e801f237601f407781f714e618e4555401f855a03a403386d9019a2b0a00dc9f90022029c2e1836706c200041b481c3038a06cc0c585db025e097c17281290b5e008c20d80270036130c5c281e5003e47b429f8569034a2be4271802b02ea0b3401a8238805746ec03e805d03ee2c32013c5db0736031c28f40238bb600042be801f00960e6c01f849e803f07941dd401186c2081400c801106c21aa40008369038a159488c801f013a020c0ac826503ca15fc016804a803f15941b08369205e44fc2e183671f661c84131823703ca012c00f811108c600ac1cc8046803f20a41c38048802301441b086a908620adc1b38001038607140d9818b0142009c008825f05ca008c0eb85a9003648c424e80c9040608742528059003e00cc166855f082605ea019c03312e9007e00f89b680b33d5c19480590122017c2098ad70ec61724467405f98ae3304656822318cd01665548b21006715b48b9401186c206cc3548051004e14940e280a102020044019805903661564209805f13622614066899880bf0adc1b3836108ea00041b481b30316024402f832915a2181c90c405f9966318c6548003193500ce47189b70e7a2b5c54b818305520ca4115858a802306cc1b086a900a2009c0e280a108620adc1b3847500020da40c580610022007c048803308b6127424d80c11962329c6358003198d00ce2e485590d521d8c02f8fe700661c542e283fb0f920ce2008c1b306d200041b0836700a21aa40308027056e062c209843108ea13d400886e708b63e3c24e85c72019018635480270a4a))) (q (q (ReplayFast.packedGroup 5 0x262400740118cbe461a007c30f0ab2104c2b6896f065202440788011139900360008009067a001c3548b210ada15640f7800116420c3c0018a8b079a05a4031807512e2013c00b4009867a001c3548001001a00245518acb156207f437b86850ec5003619e8989000d0026000833d000e1aa40018009230e197c54d805315490026000898d1541001e00080a70b92001c36680092006003419c83c2801b000418786cd0012400c0008c2f01850026059898d014d001e00080a7067a000c003807d230e197c3a2874101661b0c7fe8537200e07dc8e9840f079e024c0d9816d0146007c90781a8800f0004053833d2006001c2db85c9007610a433082a320160bdc17286c523fd001e8ca9034800b0ca40219186800700040018007000a01b419e86cd0d52006407a81970a7a03ba002c007000a0cd47d28018800b00140038001000600f42e4800905760c8c00d4009800a001c0008003007a15e4451800d0d5222848018008801b00048c3874520660cfc42c8a3f114d00160038003007a00042e484c509be03d4006809b24be0cfc1b0835f10b201c4149855b000a09ec7884005800a1282006c0010b920aec1918fa4801316e42e485e9085246140068840800f004c004800710b500262ad8001000600f42e487d90179001e2b2833f0006004c000807b111a08d4085871d116d000e001800f00da000400985c9116e223402782f90b7a216a001c00304760102001c00f00da0004003833f0012461c3a29033147e000a003c0010d5203bc007806d002a24a492f809b0572001a00ac0f50b920232007c00101ea172419e90b3003a1b3435480ef011a24a2006c5950b2e0342003c30f0185000e453830f113100060008013001d000600081ef168a003456b800f002a0034010800103de03dc026800700060cfc0be40218002029c0068ad70bda001c00783df00160cf42928a97168a238c1e68015169a013c50186ff045e05bc3474015936e26e403140078002003456b8007020600e2003c0a703de09b2001c001000e000c01c4007800200340174001802a090c00783df0122104c00380010832333c76780a1013e01ac1db4001801e0f7c20c85f70be6003c20980150122001c016824307be00340108023000205342b48adb00c62d22000c007001e104c00a8091001a32dc645832906562b4450f84230cda2b24495800106d60b5c01840238bee003c20980150122090c1ef800d09ba008c65b8329005100862fb800f0826005412183df06d2449c3434007801e104c00a809104860f7c0038021005617dc26e80230066327c1b4868680670254007402b80561064667402b88ce) (ReplayFast.packedGroup 4 0x2140268003004a000c00081bb0b721724002890b05f20a9400880b1020e00ec40c8117233a0412008c6a909c20d7479840058006000418780110d52136c19f8915000a0262008c003004e01a2006c0130012001c0008015002e0c3c026800d004a00443508924802f00540268013000e0094000800d00221a8448a4015802600240038001002e006400a8127069a40c40f7869115161b84398401580020d3400a90de8033004c004801714be0034003802500320c8c19f896b0122025c3518a5d0bee227a00cc0010a4a004452e4017801200bc00090d3002b1d1c25e89070025003e1a9834d14b5003600080090b4e003405887f10175003620980010b9240343a384bd204a004a004c0010b92006400181ef0012104c00690251f424032006c0010032001c001800b03de0cd401284d10a4a002400689031222250c12d90bb11f2013c475400d8b92400c22287f11275002600080070032000c00581ef066a009426885250ada02cc8018757121a24d44808eed2176155402788e8800f27e4000833d0006001c3548009061e0034007801712da156c00280150ecd005e000830f067a1aa40018565184229ac0b480792232271a00ac4dd00ee030a007c00100060044187833d0d52003c610804f151a0ff4943400f8002000c008833d0d52)) (q (ReplayFast.packedGroup 2 0xc002800d001200040078b21036a004486f8747097a004c27980b280270014004800d001e2c840da8007004a00040088e9506c214943b381671c9d00461a9834d14ad003e0038025000a003c35484e106c203aa007c027000a000400485a7000e00942b68757001e01f40b68e4e800b003400480070002) (ReplayFast.packedGroup 0 0xe000400580028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25472 : (runProg 6 (evenMask 217) (s25472,get4 s25472 0) p25472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have good : Claims4 f s25472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4480,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R Z5292 u112 112) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1975,(R Z6534 u95 95),Z1975,Z1975⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7274 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4791 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R (R Z5466 u91 91) u112 112),Z1167,Z1167⟩,⟨Z2221,Z6787,Z2221,Z2221⟩,⟨Z3581,(R Z7440 u46 46),Z3581,Z3581⟩⟩,⟨⟨Z440,Z4940,Z440,Z440⟩,⟨(R u60 Z1410 60),(R (R Z5692 u112 112) u127 127),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6923 u77 77) u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3787,(R Z7648 u46 46),Z3787,Z3787⟩⟩,⟨⟨Z669,(R Z5109 u114 114),Z669,Z669⟩,⟨Z1734,(R Z6134 u95 95),Z1734,Z1734⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),Z7108,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨(R Z4080 u103 103),(R (R Z7843 u46 46) u47 47),(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4568 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5352 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6653,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3376,(R (R Z7323 u77 77) u95 95),Z3376,Z3376⟩⟩,⟨⟨(R Z280 u78 78),(R Z4816 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1231 u120 120),Z5524,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2240,Z6824,Z2240,Z2240⟩,⟨Z3620,(R Z7477 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z514,Z4969,Z514,Z514⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z5753,(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩,⟨Z2665,Z6995,Z2665,Z2665⟩,⟨Z3835,(R Z7695 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z736,(R Z5151 u114 114),Z736,Z736⟩,⟨(R Z1814 u103 103),(R Z6266 u77 77),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2933 121),(R Z7133 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4150⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4692 u114 114) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5381 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R (R Z7358 u46 46) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z5546,Z1302,Z1302⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6850 u95 95),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3682,Z7526,Z3682,Z3682⟩⟩,⟨⟨(R u4 Z554 4),(R Z5014 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u126 Z1544 126),(R (R Z5817 u112 112) u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u117 Z2738 117),(R Z7044 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3882,(R Z7746 u52 52),Z3882,Z3882⟩⟩,⟨⟨(R Z784 u32 32),(R Z5201 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1860 68),Z6362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u126 (R u121 Z2978 121) 126),(R Z7182 u77 77),(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩,Z4214⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4762 u78 78) u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R (R Z5425 u91 91) u114 114),Z1121,Z1121⟩,⟨Z2178,Z6751,Z2178,Z2178⟩,⟨Z3503,(R (R (R Z7392 u46 46) u47 47) u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R Z5654 u103 103),Z1335,Z1335⟩,⟨(R u126 Z2391 126),Z6889,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3739,(R Z7588 u95 95),Z3739,Z3739⟩⟩,⟨⟨(R u68 Z590 68),Z5078,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6006,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2763 53),Z7076,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z4010 u78 78),(R (R Z7784 u47 47) u95 95),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩,⟨⟨Z888,Z5248,Z888,Z888⟩,⟨Z1925,Z6450,Z1925,Z1925⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7221,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4515 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5315 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R Z6562 u52 52),Z2030,Z2030⟩,⟨Z3333,(R Z7281 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4798 u78 78) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R Z5475 u91 91) u114 114),Z1178,Z1178⟩,⟨Z2225,Z6798,Z2225,Z2225⟩,⟨Z3589,Z7447,Z3589,Z3589⟩⟩,⟨⟨Z461,(R Z4951 u127 127),Z461,Z461⟩,⟨Z1449,(R Z5709 u103 103),Z1449,Z1449⟩,⟨Z2585,(R (R Z6929 u47 47) u77 77),Z2585,Z2585⟩,⟨Z3805,(R (R Z7657 u47 47) u95 95),Z3805,Z3805⟩⟩,⟨⟨(R Z677 u46 46),Z5128,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1749,(R Z6154 u46 46),Z1749,Z1749⟩,⟨(R u57 Z2916 57),(R Z7116 u52 52),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4594 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z5357 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2089 57),(R Z6659 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R Z7333 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z302,(R Z4821 u78 78),Z302,Z302⟩,⟨(R u57 Z1248 57),(R Z5531 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u60 Z2245 60),Z6829,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3637,Z7501,Z3637,Z3637⟩⟩,⟨⟨Z520,Z4974,Z520,Z520⟩,⟨Z1508,(R Z5761 u112 112),Z1508,Z1508⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7003 u95 95),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3854,(R Z7719 u46 46),Z3854,Z3854⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R Z5164 u127 127),(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨(R u4 Z1822 4),Z6298,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2938 121),(R (R Z7142 u47 47) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4737 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R Z5390 u112 112),Z1087,Z1087⟩,⟨Z2145,(R Z6732 u77 77),Z2145,Z2145⟩,⟨Z3451,(R (R Z7364 u77 77) u95 95),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4861 u78 78) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,(R Z5558 u127 127),Z1313,Z1313⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6859 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3710,(R Z7533 u95 95),Z3710,Z3710⟩⟩,⟨⟨(R u4 Z561 4),(R Z5035 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1567,(R (R Z5827 u114 114) u127 127),Z1567,Z1567⟩,⟨(R u117 Z2744 117),(R Z7057 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3886,(R Z7755 u46 46),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5211 u91 91) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z6386 u46 46),Z1871,Z1871⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7186 u52 52) u77 77),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4770 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5445 u91 91),Z1126,Z1126⟩,⟨Z2183,(R Z6760 u46 46),Z2183,Z2183⟩,⟨Z3530,Z7401,Z3530,Z3530⟩⟩,⟨⟨Z387,Z4909,Z387,Z387⟩,⟨Z1339,(R (R Z5662 u103 103) u127 127),Z1339,Z1339⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6901 u77 77),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3759,(R Z7599 u95 95),Z3759,Z3759⟩⟩,⟨⟨Z609,(R Z5087 u127 127),Z609,Z609⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6054,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2806,(R Z7080 u52 52),Z2806,Z2806⟩,⟨(R (R Z4023 u78 78) u112 112),(R (R (R Z7794 u47 47) u52 52) u95 95),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨(R Z913 u114 114),(R Z5257 u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1949 u46 46),Z6470,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7242,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4532 u103 103) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R (R Z5321 u91 91) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u56 Z2042 56),(R Z6579 u95 95),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3352,(R (R Z7298 u77 77) u95 95),Z3352,Z3352⟩⟩,⟨⟨Z248,(R (R Z4803 u78 78) u91 91),Z248,Z248⟩,⟨Z1182,(R (R Z5487 u91 91) u127 127),Z1182,Z1182⟩,⟨Z2232,(R Z6803 u47 47),Z2232,Z2232⟩,⟨Z3595,(R Z7455 u95 95),Z3595,Z3595⟩⟩,⟨⟨Z476,(R Z4956 u91 91),Z476,Z476⟩,⟨Z1470,(R Z5717 u103 103),Z1470,Z1470⟩,⟨Z2646,(R Z6943 u47 47),Z2646,Z2646⟩,⟨Z3826,(R Z7678 u46 46),Z3826,Z3826⟩⟩,⟨⟨Z708,(R Z5137 u127 127),Z708,Z708⟩,⟨(R Z1763 u114 114),Z6194,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2921 57),Z7122,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4628 u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5365 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2112 121),(R Z6674 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,(R (R Z7340 u47 47) u77 77),Z3413,Z3413⟩⟩,⟨⟨Z310,(R Z4840 u78 78),Z310,Z310⟩,⟨(R u121 Z1279 121),(R (R Z5535 u103 103) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 Z2261 60),(R Z6837 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3645,(R Z7510 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z540 u91 91),Z4993,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1527 96),(R Z5769 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2727 53),(R Z7018 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3861,(R (R Z7727 u46 46) u47 47),Z3861,Z3861⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z5171 u127 127),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨(R u4 Z1833 4),Z6318,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7160 u47 47),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,Z4190⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4750 u78 78) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,(R (R Z5402 u112 112) u127 127),Z1098,Z1098⟩,⟨(R Z2161 u46 46),Z6738,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3469,(R (R (R Z7368 u52 52) u77 77) u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4869 u78 78) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,(R Z5565 u127 127),Z1322,Z1322⟩,⟨(R Z2342 u125 125),(R Z6871 u47 47),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3725,(R Z7554 u47 47),Z3725,Z3725⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5046 u114 114) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,Z5958,Z1571,Z1571⟩,⟨(R u117 Z2751 117),(R Z7063 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3988 u78 78),(R Z7760 u47 47),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5221 u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1888 53),Z6406,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z3010 57),Z7196,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4777 u78 78) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R (R Z5453 u91 91) u127 127),Z1134,Z1134⟩,⟨Z2187,(R (R Z6770 u77 77) u95 95),Z2187,Z2187⟩,⟨Z3546,(R Z7419 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z396 1),(R Z4920 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1347,(R Z5673 u112 112),Z1347,Z1347⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6910,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3763,Z7633,Z3763,Z3763⟩⟩,⟨⟨Z654,(R (R Z5095 u91 91) u112 112),Z654,Z654⟩,⟨(R u1 Z1668 1),(R Z6094 u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7087,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7824 u47 47),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨Z935,Z5269,Z935,Z935⟩,⟨Z1963,Z6493,Z1963,Z1963⟩,⟨(R u128 (R u126 Z3197 126) 128),Z7252,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4558,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z5329 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6610,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3359,(R (R Z7305 u52 52) u77 77),Z3359,Z3359⟩⟩,⟨⟨Z264,(R (R (R Z4807 u78 78) u91 91) u114 114),Z264,Z264⟩,⟨(R u96 Z1213 96),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,Z6818,Z2236,Z2236⟩,⟨Z3602,(R Z7470 u46 46),Z3602,Z3602⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4960 u91 91) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R Z5732 u103 103) u112 112) u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2659,(R Z6979 u47 47),Z2659,Z2659⟩,⟨Z3830,Z7691,Z3830,Z3830⟩⟩,⟨⟨Z716,(R (R Z5147 u103 103) u127 127),Z716,Z716⟩,⟨Z1793,(R Z6234 u77 77),Z1793,Z1793⟩,⟨(R u57 Z2928 57),(R Z7128 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4132 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4656 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z5373,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2121 121),(R Z6682 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3420,(R (R Z7350 u47 47) u77 77),Z3420,Z3420⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4848 u78 78) u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1290,Z5542,Z1290,Z1290⟩,⟨(R (R Z2289 u112 112) u124 124),Z6843,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3674,Z7517,Z3674,Z3674⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5005 u103 103) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u126 Z1535 126),(R Z5795 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u53 Z2732 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3868,(R (R Z7738 u47 47) u95 95),Z3868,Z3868⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5182 u114 114) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1853 68),(R Z6334 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7173 u77 77),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4754 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R (R Z5420 u91 91) u103 103),Z1108,Z1108⟩,⟨Z2173,Z6743,Z2173,Z2173⟩,⟨Z3489,(R (R Z7384 u46 46) u77 77),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z366 68),(R Z4878 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R Z5572 u114 114),Z1329,Z1329⟩,⟨(R (R Z2347 u77 77) u125 125),(R (R Z6878 u46 46) u47 47),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3733,(R Z7576 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z583 68),(R Z5072 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),Z5978,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7068,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨(R Z3996 u78 78),(R (R Z7773 u47 47) u95 95),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨Z877,(R Z5228 u112 112),Z877,Z877⟩,⟨(R u117 Z1914 117),Z6426,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3015 57),Z7209,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4785 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1155,Z1155⟩,⟨(R Z2212 u47 47),(R (R Z6777 u52 52) u77 77),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3564,(R Z7432 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u60 Z1398 60),(R Z5681 u114 114),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6914 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3780,Z7644,Z3780,Z3780⟩⟩,⟨⟨Z660,(R Z5104 u103 103),Z660,Z660⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨(R u53 Z2821 53),(R Z7093 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4061 u91 91),(R Z7834 u47 47),(R Z4061 u91 91),(R Z4061 u91 91)⟩⟩,⟨⟨Z956,(R Z5285 u112 112),Z956,Z956⟩,⟨Z1971,Z6509,Z1971,Z1971⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7259 u95 95),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩,(R Z4398 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4483,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R Z5297 u112 112) u127 127),Z970,Z970⟩,⟨Z1976,Z6538,Z1976,Z1976⟩,⟨(R Z3237 u47 47),(R Z7275 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4792 u78 78) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1174,(R (R Z5467 u91 91) u114 114),Z1174,Z1174⟩,⟨Z2222,(R Z6789 u46 46),Z2222,Z2222⟩,⟨Z3582,(R Z7442 u52 52),Z3582,Z3582⟩⟩,⟨⟨Z446,Z4942,Z446,Z446⟩,⟨(R Z1415 u32 32),(R Z5693 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2580,(R Z6926 u77 77),Z2580,Z2580⟩,⟨Z3789,(R Z7649 u47 47),Z3789,Z3789⟩⟩,⟨⟨(R Z674 u46 46),Z5110,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1736,Z6138,Z1736,Z1736⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z7109 u95 95),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨Z4084,(R (R Z7844 u46 46) u52 52),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4586 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5353,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6654,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3380,(R (R Z7328 u46 46) u77 77),Z3380,Z3380⟩⟩,⟨⟨Z281,(R Z4818 u78 78),Z281,Z281⟩,⟨Z1235,(R Z5525 u112 112),Z1235,Z1235⟩,⟨Z2241,(R Z6825 u46 46),Z2241,Z2241⟩,⟨Z3632,(R Z7479 u46 46),Z3632,Z3632⟩⟩,⟨⟨Z515,Z4970,Z515,Z515⟩,⟨Z1500,(R Z5754 u112 112),Z1500,Z1500⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6996,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3837,(R Z7699 u95 95),Z3837,Z3837⟩⟩,⟨⟨Z738,(R Z5156 u127 127),Z738,Z738⟩,⟨Z1815,(R Z6270 u77 77),Z1815,Z1815⟩,⟨(R u121 Z2934 121),(R Z7134 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4151⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4734 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5383 u112 112),Z1076,Z1076⟩,⟨Z2136,Z6721,Z2136,Z2136⟩,⟨Z3428,(R (R Z7359 u47 47) u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,(R Z5550 u127 127),Z1305,Z1305⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z6852 u46 46) u95 95),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3684,(R Z7527 u46 46),Z3684,Z3684⟩⟩,⟨⟨(R u4 Z555 4),(R Z5015 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1564,(R Z5818 u112 112),Z1564,Z1564⟩,⟨(R u117 Z2740 117),Z7047,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3883,Z7748,Z3883,Z3883⟩⟩,⟨⟨(R u96 Z790 96),(R Z5207 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1862 68),Z6370,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7183 u77 77),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4767 u78 78) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R Z5430 u91 91) u127 127),Z1123,Z1123⟩,⟨Z2180,Z6754,Z2180,Z2180⟩,⟨Z3505,(R (R (R Z7393 u46 46) u52 52) u77 77),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4897 u78 78) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5655 u103 103),Z1336,Z1336⟩,⟨(R (R Z2396 u78 78) u112 112),Z6890,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3741,Z7591,Z3741,Z3741⟩⟩,⟨⟨(R u68 Z592 68),Z5080,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1649 96),Z6010,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7077,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,⟨(R Z4011 u78 78),(R (R Z7785 u52 52) u95 95),(R Z4011 u78 78),(R Z4011 u78 78)⟩⟩,⟨⟨Z895,Z5249,Z895,Z895⟩,⟨Z1937,Z6454,Z1937,Z1937⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7228,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,(R Z4329 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4520 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z5316 u91 91) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2032,(R Z6570 u95 95),Z2032,Z2032⟩,⟨Z3337,(R (R Z7287 u46 46) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4799 u78 78) u91 91),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R Z1179 u95 95),(R (R Z5481 u91 91) u112 112),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2226,Z6800,Z2226,Z2226⟩,⟨Z3591,(R Z7449 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z462,(R Z4952 u91 91),Z462,Z462⟩,⟨Z1450,(R (R Z5710 u103 103) u112 112),Z1450,Z1450⟩,⟨Z2613,(R Z6937 u95 95),Z2613,Z2613⟩,⟨Z3806,Z7662,Z3806,Z3806⟩⟩,⟨⟨Z705,Z5129,Z705,Z705⟩,⟨Z1760,(R Z6158 u47 47),Z1760,Z1760⟩,⟨(R u57 Z2917 57),Z7118,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4620 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5362 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2095 57),(R Z6662 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R (R Z7334 u77 77) u95 95),Z3386,Z3386⟩⟩,⟨⟨Z303,(R (R Z4825 u78 78) u127 127),Z303,Z303⟩,⟨(R u121 Z1268 121),(R Z5532 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u60 Z2248 60),(R Z6830 u95 95),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3641,Z7502,Z3641,Z3641⟩⟩,⟨⟨Z523,(R Z4978 u127 127),Z523,Z523⟩,⟨Z1517,(R Z5762 u114 114),Z1517,Z1517⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7004 u95 95),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3858,(R Z7720 u47 47),Z3858,Z3858⟩⟩,⟨⟨(R Z753 u77 77),(R Z5165 u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u4 Z1825 4),Z6302,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2942 121),(R (R Z7143 u52 52) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4171⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4740 u78 78) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z5392,Z1088,Z1088⟩,⟨Z2151,Z6733,Z2151,Z2151⟩,⟨Z3452,(R (R Z7365 u77 77) u95 95),Z3452,Z3452⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4862 u78 78) u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R Z5559 u112 112),Z1316,Z1316⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6861 u52 52),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3713,(R (R Z7536 u47 47) u95 95),Z3713,Z3713⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5036 u112 112) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1568,(R (R Z5838 u112 112) u114 114),Z1568,Z1568⟩,⟨(R u117 Z2745 117),(R Z7058 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3982 u78 78),(R Z7756 u47 47),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5212 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z6390 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7189,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4772 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R Z5446 u91 91),Z1127,Z1127⟩,⟨Z2184,(R Z6762 u52 52),Z2184,Z2184⟩,⟨Z3534,Z7405,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z389 1),Z4911,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R Z5665 u112 112),Z1340,Z1340⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6902,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3760,(R (R Z7602 u47 47) u95 95),Z3760,Z3760⟩⟩,⟨⟨Z615,(R Z5088 u91 91),Z615,Z615⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6062,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7083,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7801 u52 52),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨(R Z914 u114 114),(R Z5260 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1952,Z6474,Z1952,Z1952⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7244 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4552 u103 103) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5322 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u56 Z2044 56),(R Z6581 u95 95),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3353,(R Z7301 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z249,(R (R Z4804 u78 78) u91 91),Z249,Z249⟩,⟨(R u56 Z1186 56),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2233,(R Z6809 u95 95),Z2233,Z2233⟩,⟨Z3596,(R (R Z7457 u46 46) u95 95),Z3596,Z3596⟩⟩,⟨⟨Z482,(R Z4957 u91 91),Z482,Z482⟩,⟨Z1471,(R (R Z5724 u103 103) u127 127),Z1471,Z1471⟩,⟨Z2647,Z6961,Z2647,Z2647⟩,⟨Z3827,(R (R Z7682 u46 46) u47 47),Z3827,Z3827⟩⟩,⟨⟨Z710,(R Z5140 u103 103),Z710,Z710⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨(R u57 Z2922 57),Z7123,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4124⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4648 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5366 u103 103) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2115 121),(R Z6677 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R Z7343 u77 77),Z3415,Z3415⟩⟩,⟨⟨Z321,(R Z4841 u78 78),Z321,Z321⟩,⟨(R u121 Z1280 121),(R (R Z5536 u103 103) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,(R Z6839 u95 95),Z2264,Z2264⟩,⟨Z3651,(R Z7513 u95 95),Z3651,Z3651⟩⟩,⟨⟨Z541,(R Z4995 u112 112),Z541,Z541⟩,⟨(R u96 Z1528 96),(R (R Z5773 u112 112) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2728 53),(R Z7023 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3862,(R (R Z7728 u46 46) u52 52),Z3862,Z3862⟩⟩,⟨⟨Z758,(R (R Z5172 u112 112) u114 114),Z758,Z758⟩,⟨(R u4 Z1836 4),Z6322,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2946,(R Z7163 u46 46),Z2946,Z2946⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4751 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1099,(R (R Z5407 u114 114) u127 127),Z1099,Z1099⟩,⟨Z2164,(R Z6739 u95 95),Z2164,Z2164⟩,⟨Z3470,(R (R Z7373 u46 46) u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4875 u78 78) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1325,(R (R Z5566 u112 112) u114 114),Z1325,Z1325⟩,⟨(R (R Z2344 u77 77) u125 125),(R Z6872 u52 52),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨Z3727,(R (R Z7564 u47 47) u52 52),Z3727,Z3727⟩⟩,⟨⟨(R u68 Z577 68),(R Z5058 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1572,(R Z5966 u77 77),Z1572,Z1572⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7064 u46 46) u77 77),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨(R (R Z3990 u78 78) u91 91),(R (R Z7763 u46 46) u47 47),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨(R u65 Z851 65),Z5223,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R Z6414 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3011 57),(R Z7198 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4778 u78 78) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R (R Z5454 u91 91) u103 103),Z1135,Z1135⟩,⟨Z2188,(R Z6773 u77 77),Z2188,Z2188⟩,⟨Z3548,Z7424,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z398 1),Z4921,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5674 u114 114),Z1349,Z1349⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6911,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3775,Z7637,Z3775,Z3775⟩⟩,⟨⟨Z655,(R (R Z5096 u91 91) u114 114),Z655,Z655⟩,⟨(R u65 Z1689 65),(R Z6106 u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2817 53),Z7089,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4047 u78 78) u127 127),(R (R Z7827 u46 46) u47 47),(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨Z938,(R Z5270 u112 112),Z938,Z938⟩,⟨Z1965,Z6494,Z1965,Z1965⟩,⟨(R u128 (R u126 Z3198 126) 128),(R Z7253 u46 46),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩,(R Z4380 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4559,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z5331,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6622 u52 52),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3372,(R Z7310 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1216 96),(R Z5521 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,Z6819,Z2237,Z2237⟩,⟨Z3603,(R Z7472 u52 52),Z3603,Z3603⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4965 u91 91) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R (R Z5737 u103 103) u112 112) u127 127),(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R (R Z1496 u77 77) u95 95) u125 125)⟩,⟨Z2660,Z6982,Z2660,Z2660⟩,⟨Z3831,Z7692,Z3831,Z3831⟩⟩,⟨⟨Z717,Z5148,Z717,Z717⟩,⟨Z1799,(R Z6250 u77 77),Z1799,Z1799⟩,⟨(R u57 Z2929 57),Z7130,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4670 u112 112) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z5374,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2123 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,(R (R Z7353 u77 77) u95 95),Z3422,Z3422⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4849 u78 78) u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1291,Z5543,Z1291,Z1291⟩,⟨(R Z2290 u112 112),(R Z6844 u46 46),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3675,(R Z7520 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z546,(R (R Z5006 u103 103) u114 114),Z546,Z546⟩,⟨(R u96 Z1537 96),(R (R Z5796 u112 112) u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2735 53),Z7038,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3875,(R (R Z7739 u52 52) u95 95),Z3875,Z3875⟩⟩,⟨⟨Z780,(R Z5193 u91 91),Z780,Z780⟩,⟨(R u68 Z1854 68),(R Z6338 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2954 57),(R Z7175 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4756 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z5421 u91 91),Z1113,Z1113⟩,⟨Z2175,(R Z6744 u46 46),Z2175,Z2175⟩,⟨Z3493,(R (R Z7385 u47 47) u77 77),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4882 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5576 u114 114) u127 127),Z1330,Z1330⟩,⟨Z2379,(R (R Z6881 u47 47) u52 52),Z2379,Z2379⟩,⟨Z3735,Z7578,Z3735,Z3735⟩⟩,⟨⟨(R u68 Z586 68),(R Z5073 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),Z5982,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7071,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨(R Z4003 u78 78),(R (R Z7778 u46 46) u95 95),(R Z4003 u78 78),(R Z4003 u78 78)⟩⟩,⟨⟨Z879,(R Z5229 u114 114),Z879,Z879⟩,⟨(R u117 Z1917 117),Z6430,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z3039 121),(R Z7213 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4787 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1158,Z1158⟩,⟨Z2216,Z6781,Z2216,Z2216⟩,⟨Z3566,Z7434,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z427 65),(R Z4930 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u60 Z1403 60),Z5682,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6917 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3782,Z7645,Z3782,Z3782⟩⟩,⟨⟨Z663,Z5105,Z663,Z663⟩,⟨Z1718,Z6129,Z1718,Z1718⟩,⟨(R u53 Z2822 53),Z7095,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4064 u91 91),(R (R Z7837 u46 46) u47 47),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R Z964 u91 91),(R Z5286 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1972,Z6510,Z1972,Z1972⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7260 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4418 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4490 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z5302 u114 114) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z6542,Z1984,Z1984⟩,⟨Z3323,(R Z7279 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4793 u78 78) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1176 u95 95),(R (R Z5472 u91 91) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2223,(R Z6790 u47 47),Z2223,Z2223⟩,⟨Z3583,(R Z7444 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z452,(R Z4945 u112 112),Z452,Z452⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5697 u114 114) u127 127),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2581 u52 52),(R Z6927 u77 77),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3801,(R Z7650 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R Z675 u46 46),(R Z5114 u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1739,Z6142,Z1739,Z1739⟩,⟨(R (R u56 Z2883 56) u64 64),Z7112,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨Z4088,(R (R (R Z7849 u46 46) u47 47) u52 52),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4587 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5354,Z1018,Z1018⟩,⟨Z2083,(R Z6657 u46 46),Z2083,Z2083⟩,⟨Z3382,(R (R Z7329 u47 47) u77 77),Z3382,Z3382⟩⟩,⟨⟨Z290,(R (R Z4819 u78 78) u112 112),Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z5526 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z6826 u47 47),Z2242,Z2242⟩,⟨Z3633,(R (R Z7483 u46 46) u47 47),Z3633,Z3633⟩⟩,⟨⟨Z517,Z4971,Z517,Z517⟩,⟨Z1505,(R Z5755 u114 114),Z1505,Z1505⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6997 u46 46),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3840,(R (R Z7702 u47 47) u95 95),Z3840,Z3840⟩⟩,⟨⟨Z740,(R Z5158 u112 112),Z740,Z740⟩,⟨(R Z1817 u103 103),(R (R Z6278 u46 46) u77 77),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2936 121),(R Z7135 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4735 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,(R Z5384 u114 114),Z1077,Z1077⟩,⟨Z2138,(R Z6722 u95 95),Z2138,Z2138⟩,⟨Z3430,(R (R Z7360 u52 52) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z5552 u112 112),Z1310,Z1310⟩,⟨Z2295,(R (R Z6853 u47 47) u95 95),Z2295,Z2295⟩,⟨Z3707,(R Z7528 u47 47),Z3707,Z3707⟩⟩,⟨⟨(R u4 Z557 4),(R Z5020 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1565,(R (R Z5822 u112 112) u127 127),Z1565,Z1565⟩,⟨(R u117 Z2741 117),(R Z7053 u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3884,(R Z7750 u46 46),Z3884,Z3884⟩⟩,⟨⟨(R u96 Z792 96),(R Z5208 u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1863 68),Z6378,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2982 121),(R (R Z7184 u46 46) u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4768 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5443 u91 91) u103 103),Z1124,Z1124⟩,⟨Z2181,(R Z6755 u95 95),Z2181,Z2181⟩,⟨Z3527,(R (R (R Z7395 u47 47) u52 52) u77 77),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z378 68),(R Z4906 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R (R Z5657 u103 103) u114 114),Z1337,Z1337⟩,⟨Z2440,(R Z6892 u95 95),Z2440,Z2440⟩,⟨Z3756,Z7592,Z3756,Z3756⟩⟩,⟨⟨Z602,(R Z5081 u112 112),Z602,Z602⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6014 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z7078 u46 46),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,⟨(R Z4020 u78 78),(R (R Z7787 u46 46) u95 95),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩,⟨⟨Z901,(R Z5251 u112 112),Z901,Z901⟩,⟨(R Z1945 u46 46),(R Z6458 u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7232,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4526 u103 103) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z5318 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u56 Z2033 56),(R Z6577 u95 95),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3341,(R (R Z7290 u47 47) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z228,(R (R Z4801 u78 78) u91 91),Z228,Z228⟩,⟨(R Z1180 u95 95),(R (R Z5482 u91 91) u114 114),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2228,Z6801,Z2228,Z2228⟩,⟨Z3593,(R Z7450 u47 47),Z3593,Z3593⟩⟩,⟨⟨Z464,(R Z4954 u91 91),Z464,Z464⟩,⟨Z1461,(R (R Z5711 u103 103) u114 114),Z1461,Z1461⟩,⟨(R Z2634 u52 52),Z6940,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3809,Z7673,Z3809,Z3809⟩⟩,⟨⟨Z706,(R Z5131 u112 112),Z706,Z706⟩,⟨(R Z1761 u114 114),(R Z6162 u52 52),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2918 57),(R Z7119 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4622 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5363 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2100 57),(R Z6666 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,(R Z7337 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z304,(R (R Z4838 u78 78) u103 103),Z304,Z304⟩,⟨(R u121 Z1270 121),(R Z5533 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u60 Z2254 60),Z6833,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3642,Z7507,Z3642,Z3642⟩⟩,⟨⟨Z526,(R Z4991 u103 103),Z526,Z526⟩,⟨(R (R Z1522 u32 32) u62 62),(R Z5767 u127 127),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z7005 u46 46) u95 95),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3859,(R Z7721 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z5166 u114 114),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨(R u4 Z1827 4),Z6306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2943 121),Z7158,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4744 u78 78) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z5396 u127 127),Z1090,Z1090⟩,⟨(R Z2157 u46 46),Z6734,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3454,(R (R (R Z7366 u46 46) u77 77) u95 95),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4867 u78 78) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R Z5560 u114 114),Z1319,Z1319⟩,⟨(R Z2320 u46 46),Z6869,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3718,(R Z7544 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u4 Z564 4),(R Z5037 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1569,(R (R (R Z5842 u112 112) u114 114) u127 127),Z1569,Z1569⟩,⟨(R u117 Z2747 117),(R (R Z7059 u77 77) u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z3984 u78 78),(R Z7757 u52 52),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5214 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z6394 u52 52),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7191,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4773 u78 78) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R (R Z5447 u91 91) u112 112),Z1128,Z1128⟩,⟨Z2185,(R Z6764 u77 77),Z2185,Z2185⟩,⟨Z3539,(R Z7407 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z392 1),(R Z4914 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1343,(R Z5666 u114 114),Z1343,Z1343⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6904,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3761,(R (R Z7603 u52 52) u95 95),Z3761,Z3761⟩⟩,⟨⟨Z620,(R Z5090 u91 91),Z620,Z620⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7085,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨(R (R Z4026 u78 78) u114 114),(R Z7804 u46 46),(R (R Z4026 u78 78) u114 114),(R (R Z4026 u78 78) u114 114)⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5261 u103 103) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1959,(R Z6478 u46 46),Z1959,Z1959⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7248 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4556,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5326 u91 91) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u56 Z2047 56),(R (R Z6586 u46 46) u95 95),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3355,(R (R Z7303 u46 46) u77 77),Z3355,Z3355⟩⟩,⟨⟨Z250,(R (R Z4805 u78 78) u91 91),Z250,Z250⟩,⟨(R Z1203 u32 32),(R (R Z5489 u91 91) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2234,Z6812,Z2234,Z2234⟩,⟨Z3599,(R (R Z7458 u47 47) u95 95),Z3599,Z3599⟩⟩,⟨⟨(R Z487 u78 78),(R Z4958 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1472,(R (R Z5726 u103 103) u114 114),Z1472,Z1472⟩,⟨Z2648,(R Z6968 u47 47),Z2648,Z2648⟩,⟨Z3828,(R Z7688 u95 95),Z3828,Z3828⟩⟩,⟨⟨Z711,(R (R Z5141 u103 103) u112 112),Z711,Z711⟩,⟨Z1787,(R Z6218 u46 46),Z1787,Z1787⟩,⟨(R u57 Z2926 57),(R Z7124 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4650 u112 112) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5367 u103 103) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2117 121),(R Z6678 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,(R (R Z7344 u77 77) u95 95),Z3417,Z3417⟩⟩,⟨⟨Z328,(R (R Z4842 u78 78) u112 112),Z328,Z328⟩,⟨(R Z1282 u91 91),(R Z5537 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2270,Z6841,Z2270,Z2270⟩,⟨Z3671,Z7514,Z3671,Z3671⟩⟩,⟨⟨(R Z543 u91 91),(R Z4996 u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5774 u114 114),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u53 Z2729 53),(R Z7027 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3863,(R Z7735 u95 95),Z3863,Z3863⟩⟩,⟨⟨Z762,(R Z5173 u112 112),Z762,Z762⟩,⟨(R u68 Z1848 68),Z6326,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7164 u47 47),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4752 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1100,(R Z5411 u127 127),Z1100,Z1100⟩,⟨Z2166,Z6740,Z2166,Z2166⟩,⟨Z3471,(R (R Z7379 u46 46) u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4876 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,(R Z5567 u112 112),Z1326,Z1326⟩,⟨(R (R Z2345 u77 77) u125 125),(R Z6874 u46 46),(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,⟨Z3729,Z7568,Z3729,Z3729⟩⟩,⟨⟨(R u68 Z580 68),Z5059,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1573,Z5970,Z1573,Z1573⟩,⟨Z2753,(R (R Z7065 u47 47) u77 77),Z2753,Z2753⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7764 u46 46) u52 52),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5224 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),Z6422,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3012 57),(R Z7199 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4783 u78 78) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R (R Z5456 u91 91) u103 103),Z1137,Z1137⟩,⟨Z2189,(R (R Z6775 u46 46) u77 77),Z2189,Z2189⟩,⟨Z3550,Z7428,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z415 65),(R Z4922 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5679 u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6912,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3776,(R Z7641 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z657,(R (R Z5101 u91 91) u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6110,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2819 53),Z7090,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z4048 u78 78) u127 127),(R (R Z7830 u47 47) u52 52),(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨Z940,(R Z5271 u114 114),Z940,Z940⟩,⟨Z1968,(R Z6498 u95 95),Z1968,Z1968⟩,⟨(R u128 (R u126 Z3199 126) 128),(R Z7254 u47 47),(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4564 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z5333 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6638 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3373,(R (R Z7316 u46 46) u77 77),Z3373,Z3373⟩⟩,⟨⟨(R Z276 u78 78),(R Z4814 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),Z5522,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2238,(R Z6820 u95 95),Z2238,Z2238⟩,⟨Z3611,Z7474,Z3611,Z3611⟩⟩,⟨⟨Z493,Z4967,Z493,Z493⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z5742 u103 103) u114 114) u127 127),(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z1497 u77 77) u95 95) u125 125)⟩,⟨Z2661,Z6986,Z2661,Z2661⟩,⟨Z3832,(R Z7693 u46 46),Z3832,Z3832⟩⟩,⟨⟨Z719,Z5149,Z719,Z719⟩,⟨Z1805,(R Z6254 u77 77),Z1805,Z1805⟩,⟨(R u121 Z2930 121),Z7131,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4136⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4672 u112 112) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5375 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2125 121),(R (R Z6694 u46 46) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,(R Z7356 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4850 u78 78) u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1299,(R Z5544 u112 112),Z1299,Z1299⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6845 u47 47),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3677,(R Z7522 u95 95),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5011 u103 103) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5801 u112 112) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u53 Z2736 53),Z7042,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3880,Z7743,Z3880,Z3880⟩⟩,⟨⟨(R Z781 u32 32),Z5194,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u68 Z1857 68),(R Z6342 u52 52),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2955 57),(R Z7178 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4757 u78 78) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5423 u91 91),Z1114,Z1114⟩,⟨Z2176,(R Z6745 u47 47),Z2176,Z2176⟩,⟨Z3498,(R (R Z7388 u46 46) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R Z5580 u127 127),Z1331,Z1331⟩,⟨(R u126 Z2380 126),Z6887,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3737,Z7582,Z3737,Z3737⟩⟩,⟨⟨(R u68 Z587 68),Z5074,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5986,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2759 53),Z7072,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R Z7779 u47 47) u95 95),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨Z882,(R Z5234 u127 127),Z882,Z882⟩,⟨(R Z1919 u103 103),(R Z6434 u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7217,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4788 u78 78) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R Z5464 u91 91),Z1161,Z1161⟩,⟨Z2219,Z6783,Z2219,Z2219⟩,⟨Z3568,Z7438,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),(R Z4937 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u60 Z1404 60),(R Z5686 u127 127),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6919 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3783,Z7646,Z3783,Z3783⟩⟩,⟨⟨Z664,Z5107,Z664,Z664⟩,⟨Z1726,Z6130,Z1726,Z1726⟩,⟨(R u117 Z2845 117),(R Z7098 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z4068,(R (R Z7838 u46 46) u52 52),Z4068,Z4068⟩⟩,⟨⟨Z966,Z5287,Z966,Z966⟩,⟨Z1973,Z6514,Z1973,Z1973⟩,⟨(R Z3233 u64 64),(R (R Z7261 u46 46) u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4510 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z5313 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u47 47),Z6546,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3331,(R Z7280 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z213 65),(R Z4794 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1177 u95 95),(R (R Z5474 u91 91) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2224,Z6796,Z2224,Z2224⟩,⟨Z3586,Z7445,Z3586,Z3586⟩⟩,⟨⟨Z459,(R Z4946 u114 114),Z459,Z459⟩,⟨Z1447,(R Z5708 u103 103),Z1447,Z1447⟩,⟨(R Z2582 u52 52),(R (R Z6928 u46 46) u77 77),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3803,(R Z7654 u95 95),Z3803,Z3803⟩⟩,⟨⟨(R Z676 u46 46),(R Z5127 u103 103),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1740,Z6146,Z1740,Z1740⟩,⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z7114 u46 46),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4592,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5356 u112 112),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z6658 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,(R Z7332 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z301,(R (R Z4820 u78 78) u114 114),Z301,Z301⟩,⟨(R u57 Z1242 57),Z5527,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z6827 u52 52),Z2243,Z2243⟩,⟨Z3635,(R (R Z7484 u46 46) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z518,(R Z4972 u112 112),Z518,Z518⟩,⟨Z1506,(R Z5760 u127 127),Z1506,Z1506⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6998 u47 47),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3841,Z7718,Z3841,Z3841⟩⟩,⟨⟨Z749,(R Z5159 u114 114),Z749,Z749⟩,⟨Z1818,(R (R Z6286 u52 52) u77 77),Z1818,Z1818⟩,⟨(R u121 Z2937 121),(R Z7139 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4736 u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z5389 u127 127),Z1079,Z1079⟩,⟨Z2140,Z6725,Z2140,Z2140⟩,⟨Z3446,(R (R Z7362 u77 77) u95 95),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z341 4),(R Z4860 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,Z5554,Z1311,Z1311⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6854 u52 52) u95 95),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3708,(R Z7529 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u4 Z560 4),(R Z5029 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,(R Z5823 u114 114),Z1566,Z1566⟩,⟨(R u117 Z2742 117),(R Z7054 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3885,Z7754,Z3885,Z3885⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5210 u91 91),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1864 68),Z6382,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2999,(R (R Z7185 u47 47) u77 77),Z2999,Z2999⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4769 u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5444 u91 91),Z1125,Z1125⟩,⟨Z2182,Z6758,Z2182,Z2182⟩,⟨Z3528,Z7400,Z3528,Z3528⟩⟩,⟨⟨(R u68 Z379 68),Z4907,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z5658 u103 103),Z1338,Z1338⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6898 u47 47),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3758,(R Z7594 u47 47),Z3758,Z3758⟩⟩,⟨⟨Z603,(R Z5082 u114 114),Z603,Z603⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6022 u52 52),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2789 117),(R Z7079 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R (R Z4021 u78 78) u112 112),(R (R (R Z7791 u46 46) u47 47) u95 95),(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨Z911,(R Z5252 u114 114),Z911,Z911⟩,⟨(R Z1948 u46 46),Z6466,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u60 (R Z3076 u52 52) 60),Z7238,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩,(R Z4337 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4528 u103 103) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z5320 u91 91) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u56 Z2038 56),(R Z6578 u95 95),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3351,(R Z7297 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z244,(R (R (R Z4802 u78 78) u91 91) u103 103),Z244,Z244⟩,⟨(R Z1181 u95 95),(R Z5483 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2230,(R Z6802 u46 46),Z2230,Z2230⟩,⟨Z3594,(R Z7451 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z466,(R (R Z4955 u91 91) u103 103),Z466,Z466⟩,⟨Z1469,(R (R Z5716 u103 103) u127 127),Z1469,Z1469⟩,⟨(R Z2635 u52 52),(R Z6942 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,(R Z7674 u46 46),Z3823,Z3823⟩⟩,⟨⟨Z707,(R Z5132 u114 114),Z707,Z707⟩,⟨(R Z1762 u114 114),Z6174,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2920 57),Z7120,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4626 u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5364 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2102 57),(R Z6673 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,(R (R Z7339 u46 46) u77 77),Z3412,Z3412⟩⟩,⟨⟨Z306,(R Z4839 u78 78),Z306,Z306⟩,⟨(R u121 Z1271 121),(R Z5534 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u60 Z2259 60),(R Z6835 u46 46),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3644,(R Z7509 u47 47),Z3644,Z3644⟩⟩,⟨⟨Z532,Z4992,Z532,Z532⟩,⟨(R (R Z1526 u32 32) u62 62),(R (R Z5768 u112 112) u114 114),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨(R u53 Z2726 53),(R (R Z7006 u47 47) u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3860,(R Z7723 u46 46),Z3860,Z3860⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),Z5167,(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨(R u4 Z1831 4),Z6310,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2944 121),(R Z7159 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4745 u78 78) u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z5397 u112 112) u114 114),Z1093,Z1093⟩,⟨(R Z2159 u46 46),Z6737,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3456,(R (R (R Z7367 u47 47) u77 77) u95 95),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z351 4),(R Z4868 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1320,Z5561,Z1320,Z1320⟩,⟨(R Z2321 u47 47),(R Z6870 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3719,(R Z7553 u46 46),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5041 u112 112) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1570,(R (R Z5856 u114 114) u127 127),Z1570,Z1570⟩,⟨(R u117 Z2748 117),(R Z7062 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3986 u78 78),(R Z7759 u46 46),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5215 u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),Z6402,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7193 u95 95),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4774 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z5448 u91 91) u114 114),Z1129,Z1129⟩,⟨Z2186,(R Z6769 u77 77),Z2186,Z2186⟩,⟨Z3545,(R Z7414 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z395 1),(R Z4915 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1346,(R Z5671 u127 127),Z1346,Z1346⟩,⟨Z2472,(R Z6908 u95 95),Z2472,Z2472⟩,⟨Z3762,(R (R Z7630 u47 47) u52 52),Z3762,Z3762⟩⟩,⟨⟨Z653,(R Z5094 u91 91),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z6086 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7086 u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨(R (R Z4045 u78 78) u127 127),(R Z7820 u47 47),(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5267 u103 103) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1961,(R Z6486 u52 52),Z1961,Z1961⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7251,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4557,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z5328,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u56 Z2050 56),(R (R Z6594 u52 52) u95 95),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3357,(R (R Z7304 u47 47) u77 77),Z3357,Z3357⟩⟩,⟨⟨Z251,(R (R (R Z4806 u78 78) u91 91) u112 112),Z251,Z251⟩,⟨(R u96 Z1210 96),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2235,(R Z6814 u46 46),Z2235,Z2235⟩,⟨Z3601,(R Z7464 u46 46),Z3601,Z3601⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4959 u91 91) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1473,(R (R Z5731 u103 103) u127 127),Z1473,Z1473⟩,⟨Z2649,Z6972,Z2649,Z2649⟩,⟨Z3829,Z7689,Z3829,Z3829⟩⟩,⟨⟨Z713,(R (R Z5142 u103 103) u114 114),Z713,Z713⟩,⟨Z1789,(R Z6226 u52 52),Z1789,Z1789⟩,⟨(R u57 Z2927 57),(R Z7126 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4652 u112 112) u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5372 u103 103) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2119 121),(R Z6679 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3418,(R (R Z7349 u46 46) u77 77),Z3418,Z3418⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4843 u78 78) u114 114),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1288,(R (R Z5541 u103 103) u127 127),Z1288,Z1288⟩,⟨Z2272,Z6842,Z2272,Z2272⟩,⟨Z3672,Z7516,Z3672,Z3672⟩⟩,⟨⟨(R Z544 u91 91),(R Z5001 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u126 Z1533 126),(R (R Z5778 u114 114) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u53 Z2731 53),(R Z7028 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3866,(R (R Z7737 u46 46) u95 95),Z3866,Z3866⟩⟩,⟨⟨Z773,(R (R Z5177 u112 112) u127 127),Z773,Z773⟩,⟨(R u68 Z1851 68),Z6330,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7167 u46 46) u47 47),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4753 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R Z5419 u91 91),Z1101,Z1101⟩,⟨Z2171,Z6742,Z2171,Z2171⟩,⟨Z3472,(R Z7383 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4877 u78 78) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R (R Z5571 u112 112) u127 127),Z1328,Z1328⟩,⟨(R (R Z2346 u77 77) u125 125),(R Z6875 u47 47),(R (R Z2346 u77 77) u125 125),(R (R Z2346 u77 77) u125 125)⟩,⟨Z3732,(R Z7575 u47 47),Z3732,Z3732⟩⟩,⟨⟨(R u68 Z581 68),(R Z5066 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1574 u32 32),Z5974,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z7066 u52 52) u77 77),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨(R Z3994 u78 78),(R (R Z7766 u47 47) u52 52),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩,⟨⟨Z864,Z5227,Z864,Z864⟩,⟨(R u117 Z1907 117),Z6425,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z3014 57),(R Z7200 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4274⟩⟩,⟨⟨⟨Z175,(R (R Z4784 u78 78) u91 91),Z175,Z175⟩,⟨Z1146,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1146,Z1146⟩,⟨Z2198,(R (R Z6776 u47 47) u77 77),Z2198,Z2198⟩,⟨Z3563,(R Z7430 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z421 65),Z4925,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5680 u112 112),Z1394,Z1394⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6913 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3778,(R Z7643 u95 95),Z3778,Z3778⟩⟩,⟨⟨Z658,Z5103,Z658,Z658⟩,⟨Z1706,Z6114,Z1706,Z1706⟩,⟨(R u53 Z2820 53),(R Z7091 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z4056,(R Z7833 u46 46),Z4056,Z4056⟩⟩,⟨⟨Z941,(R Z5276 u127 127),Z941,Z941⟩,⟨Z1970,Z6502,Z1970,Z1970⟩,⟨(R u128 (R u126 Z3200 126) 128),(R Z7255 u52 52),(R u128 (R u126 Z3200 126) 128),(R u128 (R u126 Z3200 126) 128)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4566 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5339 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6646 u52 52),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3375,(R (R Z7317 u47 47) u77 77),Z3375,Z3375⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4815 u78 78) u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),Z5523,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2239,Z6823,Z2239,Z2239⟩,⟨Z3613,(R Z7475 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z512,(R Z4968 u103 103),Z512,Z512⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z5746 u103 103) u127 127),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2663,(R Z6992 u95 95),Z2663,Z2663⟩,⟨Z3833,(R Z7694 u47 47),Z3833,Z3833⟩⟩,⟨⟨Z722,(R Z5150 u112 112),Z722,Z722⟩,⟨(R Z1813 u103 103),(R Z6262 u77 77),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2932 121),Z7132,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4142⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4690 u114 114) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5376 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R (R Z6702 u47 47) u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7357 u77 77),Z3425,Z3425⟩⟩,⟨⟨Z334,(R (R Z4851 u78 78) u103 103),Z334,Z334⟩,⟨Z1300,(R Z5545 u114 114),Z1300,Z1300⟩,⟨(R Z2292 u124 124),(R Z6846 u52 52),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3680,Z7525,Z3680,Z3680⟩⟩,⟨⟨(R u4 Z551 4),Z5013,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5806 u114 114) u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u117 Z2737 117),Z7043,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3881,(R Z7744 u46 46),Z3881,Z3881⟩⟩,⟨⟨(R Z783 u32 32),Z5198,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1859 68),Z6358,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2956 57),(R (R Z7179 u77 77) u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4761 u78 78) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R (R Z5424 u91 91) u112 112),Z1116,Z1116⟩,⟨Z2177,(R Z6746 u52 52),Z2177,Z2177⟩,⟨Z3501,(R (R Z7389 u47 47) u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,(R Z5653 u103 103),Z1334,Z1334⟩,⟨(R u126 Z2382 126),Z6888,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3738,(R Z7586 u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u68 Z589 68),(R Z5077 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5990,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2760 53),(R Z7073 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4009 u78 78),(R (R Z7783 u46 46) u95 95),(R Z4009 u78 78),(R Z4009 u78 78)⟩⟩,⟨⟨Z885,(R Z5247 u103 103),Z885,Z885⟩,⟨Z1924,(R Z6442 u52 52),Z1924,Z1924⟩,⟨(R u60 Z3062 60),Z7220,(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4789 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1165,(R Z5465 u91 91),Z1165,Z1165⟩,⟨Z2220,(R Z6784 u95 95),Z2220,Z2220⟩,⟨Z3570,Z7439,Z3570,Z3570⟩⟩,⟨⟨(R Z436 u77 77),Z4938,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u60 Z1409 60),(R (R Z5687 u112 112) u114 114),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6921 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3784,Z7647,Z3784,Z3784⟩⟩,⟨⟨Z666,(R Z5108 u112 112),Z666,Z666⟩,⟨Z1729,Z6131,Z1729,Z1729⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7107,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,⟨Z4076,(R (R Z7840 u47 47) u52 52),Z4076,Z4076⟩⟩,⟨⟨(R Z967 u91 91),(R Z5291 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,(R Z6526 u52 52),Z1974,Z1974⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7262 u47 47) u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R Z4472 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25472 ok25472)
