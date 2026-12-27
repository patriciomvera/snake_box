import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s19419 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131956025983052) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 990893083023835156) (lf 15637815465) (lf 15637815465)) (lf 141302345474257) (lf 3162439)) (node (node (lf 7453250302387237781643) (lf 1022405085873045518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 990888686051000356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1859755) (lf 98964972666932)) (node (node (lf 5972893719) (lf 1022424878559035428) (lf 5972893719) (lf 5972893719)) (node (lf 4228325409) (lf 1153049060707205182) (lf 4228325409) (lf 4228325409)) (lf 8389566549) (lf 138553498574972)) (node (node (lf 12819030159) (lf 17181728988) (lf 12819030159) (lf 12819030159)) (lf 663623) (lf 3326211) (lf 1035947773143072820))) (node (node (node (lf 7158066364012550996100) (lf 131956428636244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637135) (lf 1153009475603660822) (lf 11879637135) (lf 11879637135)) (lf 1859779) (lf 3457383)) (node (node (lf 3288604689) (lf 124807187431444) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 6789194543922755797030) (lf 105015777091735) (lf 105015777091735)) (lf 16980517101) (lf 102260219002885)) (node (node (lf 1269787) (lf 1022424879364341808) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 2023607) (lf 119858981683244)) (node (node (lf 2617548835) (lf 1153018271025725452) (lf 2617548835) (lf 2617548835)) (lf 1080987069898621072) (lf 3244303) (lf 1080963973643927606))) (node (node (node (lf 1630343) (lf 131956429504624) (lf 1630343) (lf 1630343)) (node (lf 16174686353) (lf 990888685379911706) (lf 16174686353) (lf 16174686353)) (lf 9076870068535266394310) (lf 3219847)) (node (node (lf 5570207763) (lf 1022431474689376278) (lf 5570207763) (lf 5570207763)) (node (lf 101717107974297) (lf 990900781484392496) (lf 101717107974297) (lf 101717107974297)) (lf 141303419314353) (lf 131950321729612)) (node (node (lf 12684894363) (lf 124807321976894) (lf 12684894363) (lf 12684894363)) (lf 1035945575395639430) (lf 17248755897) (lf 138546787221548)) (node (node (lf 8412526037914533249156) (lf 1153009475066789902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108004270019068102) (lf 3211553) (lf 117660227043386))) (node (node (node (lf 1646737) (lf 1022405085738827788) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 140750106132512) (lf 1482805) (lf 1482805)) (lf 15638241449) (lf 8926101548)) (node (node (lf 10182981059645284720644) (lf 1022408385615937568) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227823600260169882) (lf 120959433932868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056437) (lf 125358687969380)) (node (node (lf 14832607373) (lf 140752723673156) (lf 14832607373) (lf 14832607373)) (lf 14027399365) (lf 208915598835820) (lf 1035953265466703916)) (node (node (lf 3825541159) (lf 846759203250028564) (lf 3825541159) (lf 3825541159)) (lf 121510733439179) (lf 3522869) (lf 1080983769819512890)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956428636236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 120958896734228) (lf 3959791659) (lf 3959791659)) (lf 123709622460577) (lf 3244369)) (node (node (lf 79174300680324) (lf 1022418280012775438) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424645268) (lf 7231952429390097743908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1941613) (lf 1026919680147488820)) (node (node (lf 3825475609) (lf 140752723410980) (lf 3825475609) (lf 3825475609)) (node (lf 175926021586976) (lf 140752253911108) (lf 175926021586976) (lf 175926021586976)) (lf 7852433461) (lf 1080989263820882020)) (node (node (lf 104464343318670) (lf 5903624713299868942348) (lf 104464343318670) (lf 104464343318670)) (lf 581647) (lf 3178761) (lf 1080987067951743028))) (node (node (node (lf 565253) (lf 126458468679782) (lf 565253) (lf 565253)) (node (lf 12819193999) (lf 1153018271696814102) (lf 12819193999) (lf 12819193999)) (lf 107598678076773038304280644) (lf 3457387)) (node (node (lf 10805715087) (lf 124809334915092) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669463) (lf 140750106181670) (lf 135802102669463) (lf 135802102669463)) (lf 1974511) (lf 1035930177802911802)) (node (node (lf 1269899) (lf 124809335144496) (lf 1269899) (lf 1269899)) (lf 1026930679425286276) (lf 17249001689) (lf 102259682132012)) (node (node (lf 12013854883) (lf 7674701295563557027852) (lf 12013854883) (lf 12013854883)) (lf 14430134467) (lf 3227925) (lf 1080981570527821878))) (node (node (node (lf 598033) (lf 1135032465053679716) (lf 598033) (lf 598033)) (node (lf 3959857203) (lf 990906277566218266) (lf 3959857203) (lf 3959857203)) (lf 62129454243941) (lf 3441021)) (node (node (lf 12013707411) (lf 140754333909014) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1153040263674527792) (lf 12416622761) (lf 12416622761)) (lf 9445818464107210014896) (lf 14630821972)) (node (node (lf 12684845197) (lf 15235514556) (lf 12684845197) (lf 12684845197)) (lf 5973286983) (lf 1153056760913395896) (lf 125351037141036)) (node (node (lf 10846928731713944436742) (lf 7674674275065304383502) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1108004270018969750) (lf 3227941) (lf 119859250364474))) (node (node (node (lf 7379454317793767374980) (lf 1022418279878557708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103916265447603) (lf 1153029267484344352) (lf 103916265447603) (lf 103916265447603)) (lf 892971) (lf 14630821932)) (node (node (lf 10256632912558071889926) (lf 1022424878290599968) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16980091061) (lf 120960239239248) (lf 16980091061) (lf 16980091061)) (lf 2056439) (lf 15034171525)) (node (node (lf 990895282853200012) (lf 124809335324742) (lf 990895282853200012) (lf 990895282853200012)) (lf 15638077641) (lf 141304224522429) (lf 981886985428222004)) (node (node (lf 7046766629) (lf 7674566191972782178324) (lf 7046766629) (lf 7046766629)) (lf 1126020867820241098) (lf 3391803) (lf 1135030263882940474)))) (node (node (node (node (lf 1138823) (lf 131955757547604) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 1153029266679037972) (lf 12550758563) (lf 12550758563)) (lf 1153045214430691488) (lf 3277145)) (node (node (lf 1187857) (lf 124809334865934) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 855787294299766820) (lf 31339772698647) (lf 31339772698647)) (lf 7584194605) (lf 837769595174993974)) (node (node (lf 12416393367) (lf 1022425978204897318) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 140752254009424) (lf 13356277955) (lf 13356277955)) (lf 16980549861) (lf 1135033558995271782)) (node (node (lf 158331889188880) (lf 1153003977374351372) (lf 158331889188880) (lf 158331889188880)) (lf 62127843418129) (lf 3293449) (lf 981886985562439734))) (node (node (node (lf 1613957) (lf 131956429471856) (lf 1613957) (lf 1613957)) (node (lf 1071953479747289230) (lf 990900779739562006) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 9003074085041039229124) (lf 3457393)) (node (node (lf 14026940557) (lf 1022405086409916438) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 1153022671488221232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1657386792527921232) (lf 1135009369605242938)) (node (node (lf 12550627467) (lf 124807187726392) (lf 12550627467) (lf 12550627467)) (lf 12027736542807803314182) (lf 16577667257) (lf 1026922976333217836)) (node (node (lf 29140078370853) (lf 1153035863212032012) (lf 29140078370853) (lf 29140078370853)) (lf 48933972369477) (lf 3211543) (lf 1035947773277290550))) (node (node (node (lf 1384583) (lf 1080989269927788644) (lf 1384583) (lf 1384583)) (node (lf 12148170915) (lf 1153049058291286042) (lf 12148170915) (lf 12148170915)) (lf 132506789404901) (lf 3383707)) (node (node (lf 14161207443) (lf 1022418280818081818) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 8560145035292481929272) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9445818463007429755056) (lf 125353251864660)) (node (node (lf 12684894357) (lf 1022424880303865918) (lf 12684894357) (lf 12684894357)) (lf 7047028805) (lf 2072827) (lf 138552827412524)) (node (node (lf 127005875314855) (lf 7674701296663068655630) (lf 127005875314855) (lf 127005875314855)) (lf 189121973256216) (lf 3309863) (lf 119861130248250))) (node (node (node (lf 5033271307) (lf 1022425976460066828) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995733) (lf 1044956070567280672) (lf 103915996995733) (lf 103915996995733)) (lf 2056429) (lf 126452763508780)) (node (node (lf 12282159251) (lf 124809335013408) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 140751985410136) (lf 516155) (lf 516155)) (lf 2056419) (lf 138553095847941)) (node (node (lf 10805797007) (lf 124809335406672) (lf 10805797007) (lf 10805797007)) (lf 630859) (lf 9445872513900345000124) (lf 123157382529076)) (node (node (lf 11342766245) (lf 6789140490831622602772) (lf 11342766245) (lf 11342766245)) (lf 1126020317460381850) (lf 3350935) (lf 126450682986572)))) (node (node (node (node (lf 1597579) (lf 131956025983060) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292748) (lf 1153049057888632852) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 827491) (lf 3391845)) (node (node (lf 5435957263) (lf 1022405086275698708) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091763) (lf 1153025969217847332) (lf 105015777091763) (lf 105015777091763)) (lf 8389501005) (lf 1026920779524898870)) (node (node (lf 12416458905) (lf 140754334040102) (lf 12416458905) (lf 12416458905)) (lf 14161600707) (lf 974903) (lf 1026919677798285356)) (node (node (lf 15100813465) (lf 1153009474932572172) (lf 15100813465) (lf 15100813465)) (lf 131956429430984) (lf 3260685) (lf 117659958607926))) (node (node (node (lf 581639) (lf 1135033564296872038) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1153049058022850582) (lf 1450033) (lf 1450033)) (lf 1892455) (lf 3539315)) (node (node (lf 7674638256168252850316) (lf 1022418280549646358) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 140750106263600) (lf 1515577) (lf 1515577)) (lf 141303419363505) (lf 14362402892)) (node (node (lf 14698111123) (lf 124809335210040) (lf 14698111123) (lf 14698111123)) (lf 963880284776317062) (lf 16443580601) (lf 14630354988)) (node (node (lf 125905424130211) (lf 6789068429939049660430) (lf 125905424130211) (lf 125905424130211)) (lf 119311441748119) (lf 3326231) (lf 1080987068085960758))) (node (node (node (lf 1384581) (lf 1022395190134030348) (lf 1384581) (lf 1384581)) (node (lf 12282388627) (lf 990888685782564896) (lf 12282388627) (lf 12282388627)) (lf 132506789404841) (lf 3539327)) (node (node (lf 1220629) (lf 1022435873004388378) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 990910677626060856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 974899) (lf 14631485573)) (node (node (lf 14832607393) (lf 1022431477776384068) (lf 14832607393) (lf 14832607393)) (lf 13490512069) (lf 208915598835820) (lf 138553095847980)) (node (node (lf 8486322021408760414342) (lf 1044956069359321102) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14564384921) (lf 3309873) (lf 1135024766324801594))) (node (node (node (lf 11476770955) (lf 1044959917515800588) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 846773497975144484) (lf 134702591025317) (lf 134702591025317)) (lf 2056431) (lf 819754097153851444)) (node (node (lf 1253401) (lf 1022408385884373028) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 990906279982137406) (lf 12819325111) (lf 12819325111)) (lf 1728691) (lf 125359358771207)) (node (node (lf 12819112079) (lf 124809335472216) (lf 12819112079) (lf 12819112079)) (lf 119860392116362) (lf 17249050849) (lf 119861130199092)) (node (node (lf 11879653541) (lf 990888684977258516) (lf 11879653541) (lf 11879653541)) (lf 138553499295962) (lf 3522881) (lf 125358687682636))))) (node (node (node (node (node (lf 155659) (lf 138553095848012) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 8560117993903508357140) (lf 15637881001) (lf 15637881001)) (lf 123709890896033) (lf 3293511)) (node (node (lf 42334217707533) (lf 1022407284896333838) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 8560081973902582349860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056363) (lf 117659824857140)) (node (node (lf 2214797333) (lf 1022431475628900388) (lf 2214797333) (lf 2214797333)) (node (lf 4228259873) (lf 7674737355146901635140) (lf 4228259873) (lf 4228259873)) (lf 8389566517) (lf 138553498501127)) (node (node (lf 855771900466610318) (lf 17181925596) (lf 855771900466610318) (lf 855771900466610318)) (lf 5436399631) (lf 3416479) (lf 1080983769416859700))) (node (node (node (lf 106501) (lf 138553498501204) (lf 106501) (lf 106501)) (node (lf 12819243151) (lf 1153012774138593302) (lf 12819243151) (lf 12819243151)) (lf 1859747) (lf 3309929)) (node (node (lf 5436088337) (lf 1022424877485293588) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 8560081975002093977638) (lf 135802505339063) (lf 135802505339063)) (lf 16980484325) (lf 102260219002887)) (node (node (lf 1270046982567772170) (lf 1022425978875985968) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 97926090784102505085681668) (lf 16577781975) (lf 123157516566572)) (node (node (lf 11208532131) (lf 7674674273965792755724) (lf 11208532131) (lf 11208532131)) (lf 1080987069898621072) (lf 3260687) (lf 119861130215478))) (node (node (node (lf 139271) (lf 138553499271292) (lf 139271) (lf 139271)) (node (lf 131953274978448) (lf 1153018271965249562) (lf 131953274978448) (lf 131953274978448)) (lf 9076870068535266394278) (lf 3375485)) (node (node (lf 1812127763) (lf 1022435872735952918) (lf 1812127763) (lf 1812127763)) (node (lf 12416639157) (lf 1153030368069730352) (lf 12416639157) (lf 12416639157)) (lf 132506789224625) (lf 138547391594572)) (node (node (lf 14832378011) (lf 124807724630084) (lf 14832378011) (lf 14832378011)) (lf 1646665) (lf 15638143161) (lf 14361985068)) (node (node (lf 1026919682161262724) (lf 7674638246268285353998) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 972895731106496662) (lf 3244321) (lf 119859250298938))) (node (node (node (lf 1384601) (lf 1022407284762116108) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 990896382364074016) (lf 31339638464533) (lf 31339638464533)) (lf 16175145161) (lf 9060319276)) (node (node (lf 12147925139) (lf 1022413883174158368) (lf 12147925139) (lf 12147925139)) (node (lf 12685107381) (lf 140750643232836) (lf 12685107381) (lf 12685107381)) (lf 2007267) (lf 126458199580774)) (node (node (lf 846764701211852940) (lf 140754334285892) (lf 846764701211852940) (lf 846764701211852940)) (lf 14564270277) (lf 208915598835820) (lf 1080989262411497516)) (node (node (lf 7046766631) (lf 1153003977911222292) (lf 7046766631) (lf 7046766631)) (lf 121510733439131) (lf 3424567) (lf 1135026965348057146)))) (node (node (node (node (lf 1138821) (lf 138553498501196) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 140750106034196) (lf 1400995) (lf 1400995)) (lf 141302345441441) (lf 3178841)) (node (node (lf 1215980696489771014) (lf 1022424877082640398) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1499191) (lf 990893084097576996) (lf 1499191) (lf 1499191)) (lf 7584194661) (lf 1035926879268028468)) (node (node (lf 5972959257) (lf 140754334023716) (lf 5972959257) (lf 5972959257)) (node (lf 1441185969377509408) (lf 8560226107782356140102) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 2072821) (lf 1135032459349426276)) (node (node (lf 104464343285902) (lf 7231790286609372577804) (lf 104464343285902) (lf 104464343285902)) (lf 1712209) (lf 3211529) (lf 1135030263480287284))) (node (node (node (lf 1155205) (lf 131956026818672) (lf 1155205) (lf 1155205)) (node (lf 12819161231) (lf 990893083158052886) (lf 12819161231) (lf 12819161231)) (lf 107598678076773038304280612) (lf 3285391)) (node (node (lf 11879456911) (lf 1044959918052671508) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841255) (lf 7674674293757002055728) (lf 105015642841255) (lf 105015642841255)) (lf 1958119) (lf 1035930177937129530)) (node (node (lf 1532059) (lf 1044959919931719728) (lf 1532059) (lf 1532059)) (lf 125357547602052) (lf 17249001657) (lf 102260219002924)) (node (node (lf 12013887651) (lf 7674728317161321299980) (lf 12013887651) (lf 12013887651)) (lf 14430134419) (lf 3277077) (lf 1135024766056366134))) (node (node (node (lf 79791760605869320014184452) (lf 1080990369036763238) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959873587) (lf 1153035864151556122) (lf 3959873587) (lf 3959873587)) (lf 62129454243913) (lf 3473789)) (node (node (lf 14161191059) (lf 1022405086678351898) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 140752253747248) (lf 12416622745) (lf 12416622745)) (lf 8892402629997261095088) (lf 14630420487)) (node (node (lf 14832328845) (lf 127558584074344) (lf 14832328845) (lf 14832328845)) (lf 7047028807) (lf 1108019664322756792) (lf 131948912214060)) (node (node (lf 10847144904496058220550) (lf 1153022669206519822) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1108003719927611542) (lf 3162407) (lf 123157785247802))) (node (node (node (lf 1138699) (lf 124807187365900) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 990906277968871456) (lf 101716973740197) (lf 101716973740197)) (lf 1630362445313294378) (lf 15033475116)) (node (node (lf 1252013892092182534) (lf 1022425977802244128) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 138551150198964) (lf 140751448539216) (lf 138551150198964) (lf 138551150198964)) (lf 2023651) (lf 15034171527)) (node (node (lf 990895282450497676) (lf 1044959921408114758) (lf 990895282450497676) (lf 990895282450497676)) (lf 15638143177) (lf 139104127525053) (lf 98961684267060)) (node (node (lf 3825606697) (lf 990879888884105236) (lf 3825606697) (lf 3825606697)) (lf 1126020867820241050) (lf 3440955) (lf 14630420556)))) (node (node (node (node (lf 1204359) (lf 15034171476) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 1153035863748902932) (lf 12550758539) (lf 12550758539)) (lf 1153045214430625952) (lf 3342681)) (node (node (lf 1140973581) (lf 1044959917650018318) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 140750106165284) (lf 34638307581975) (lf 34638307581975)) (lf 8389501029) (lf 100064484229174)) (node (node (lf 14563877015) (lf 1022431475763118118) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 1153049061915164752) (lf 13624713411) (lf 13624713411)) (lf 16980549813) (lf 1135039056419192944)) (node (node (lf 1319065) (lf 6493974566855176880140) (lf 1319065) (lf 1319065)) (lf 12396716465226405969936) (lf 3178765) (lf 1008908583326662710))) (node (node (node (lf 122887) (lf 138553499238524) (lf 122887) (lf 122887)) (node (lf 1071961176731369614) (lf 1153035863883120662) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9003074085041039229092) (lf 3482023)) (node (node (lf 11879587985) (lf 1022407285433204758) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 882808892869345328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1657386792527921200) (lf 1135009369000722439)) (node (node (lf 14698111115) (lf 1022424879901212728) (lf 14698111115) (lf 14698111115)) (lf 127007083520195) (lf 17248985305) (lf 1135009369000722476)) (node (node (lf 55528357437477) (lf 1044956069225103372) (lf 55528357437477) (lf 55528357437477)) (lf 46734814781461) (lf 3227927) (lf 1080983769551077430))) (node (node (node (lf 1646727) (lf 1080990369439416422) (lf 1646727) (lf 1646727)) (node (lf 12148170899) (lf 846766900636844064) (lf 12148170899) (lf 12148170899)) (lf 15638257893) (lf 3408255)) (node (node (lf 12013756563) (lf 124807187480602) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 1153025970560024632) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 974965) (lf 125351037140999)) (node (node (lf 14832378005) (lf 1022431477373730878) (lf 14832378005) (lf 14832378005)) (lf 5973352521) (lf 2056411) (lf 15034171436)) (node (node (lf 12282290339) (lf 1153030365788028942) (lf 12282290339) (lf 12282290339)) (lf 1549287205720621080) (lf 3375405) (lf 123159665131578))) (node (node (node (lf 1812062219) (lf 1022431474018287628) (lf 1812062219) (lf 1812062219)) (node (lf 103916265447589) (lf 140752253616160) (lf 103916265447589) (lf 103916265447589)) (lf 1941707) (lf 131950321729580)) (node (node (lf 14429642899) (lf 1044959918857977888) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 17181671612) (lf 516151) (lf 516151)) (lf 2056403) (lf 138553095921788)) (node (node (lf 12819112091) (lf 1044959922079203408) (lf 12819112091) (lf 12819112091)) (lf 5167996939) (lf 9335178535360133824700) (lf 119858847711284)) (node (node (lf 11879653543) (lf 7231862348601457147924) (lf 11879653543) (lf 11879653543)) (lf 15101305051) (lf 3375425) (lf 131948912214092)))) (node (node (node (node (lf 1335443) (lf 138553095848020) (lf 1335443) (lf 1335443)) (node (lf 12819243179) (lf 846761402407534614) (lf 12819243179) (lf 12819243179)) (lf 843875) (lf 3424613)) (node (node (lf 2214731789) (lf 1022408384810631188) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1153029267752779812) (lf 101717107957927) (lf 101717107957927)) (lf 8389500973) (lf 1035927978779656246)) (node (node (lf 14563942553) (lf 1022418282294476848) (lf 14563942553) (lf 14563942553)) (lf 14161633475) (lf 7986798647) (lf 100060658843692)) (node (node (lf 15100813457) (lf 7231916387398939181068) (lf 15100813457) (lf 15100813457)) (lf 123159329702032) (lf 3326221) (lf 119858981863478))) (node (node (node (lf 1171591) (lf 1135039061855010928) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 1153009475872096282) (lf 7583703085) (lf 7583703085)) (lf 57731273252903) (lf 3252619)) (node (node (lf 1204243) (lf 124807187447830) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 990896383437815856) (lf 3825655861) (lf 3825655861)) (lf 141303419347153) (lf 14630821964)) (node (node (lf 14698111115) (lf 1044959920468590648) (lf 14698111115) (lf 14698111115)) (lf 1035937878814244998) (lf 16443449529) (lf 15033008172)) (node (node (lf 125906229436579) (lf 7305586271203111387150) (lf 125906229436579) (lf 125906229436579)) (lf 119311441649815) (lf 3162395) (lf 1135030263614505014))) (node (node (node (lf 1646725) (lf 1022398488668962828) (lf 1646725) (lf 1646725)) (node (lf 12550824099) (lf 1153018272367902752) (lf 12550824099) (lf 12550824099)) (lf 15638257865) (lf 98964972404780)) (node (node (lf 10182836929063844724740) (lf 124809334964250) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 1044956072177893432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 811059) (lf 14631485575)) (node (node (lf 12684796045) (lf 1022435875822960708) (lf 12684796045) (lf 12684796045)) (lf 14027399367) (lf 208915598835820) (lf 125359358771244)) (node (node (lf 1384489) (lf 140752253468686) (lf 1384489) (lf 1384489)) (lf 15101272265) (lf 3375413) (lf 123159933567034))) (node (node (node (lf 13624254603) (lf 140752723214348) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 7231916400593078714404) (lf 134702591025301) (lf 134702591025301)) (lf 1958091) (lf 819754097288069172)) (node (node (lf 1677910037) (lf 1022413883442593828) (lf 1677910037) (lf 1677910037)) (node (lf 1564859) (lf 1153035866567475262) (lf 1564859) (lf 1564859)) (lf 9224480056518695862450) (lf 125359359058020)) (node (node (lf 10403111055) (lf 140752723837016) (lf 10403111055) (lf 10403111055)) (lf 44535388921869) (lf 17248952545) (lf 1135024765922148404)) (node (node (lf 12416524453) (lf 1153018271562596372) (lf 12416524453) (lf 12416524453)) (lf 123709890961617) (lf 3547567) (lf 126458199326796))))) (node (node (node (node (node (lf 286731) (lf 125359358771276) (lf 286731) (lf 286731)) (node (lf 8560118009301034123428) (lf 1153022669609173012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141302345474209) (lf 3342663)) (node (node (lf 9887652990688889487364) (lf 1022408384407977998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002839869819446395028) (lf 1153018272636338212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1663147) (lf 123157382996020)) (node (node (lf 3825410069) (lf 124809335046180) (lf 3825410069) (lf 3825410069)) (node (lf 3825606689) (lf 8560181070686570725444) (lf 3825606689) (lf 3825606689)) (lf 7852564565) (lf 1035953267547095140)) (node (node (lf 87971266216078) (lf 140753059471464) (lf 87971266216078) (lf 87971266216078)) (lf 663567) (lf 3547567) (lf 1135026964945403956))) (node (node (node (lf 172037) (lf 1035953265466703956) (lf 172037) (lf 172037)) (node (lf 16040583345) (lf 846773497035620374) (lf 16040583345) (lf 16040583345)) (lf 1876069) (lf 3359083)) (node (node (lf 5436219409) (lf 1022431474555158548) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 1153018272770555942) (lf 101717107859607) (lf 101717107859607)) (lf 138554573168868) (lf 117660227510330)) (node (node (lf 155032951603210) (lf 1022431476434206768) (lf 155032951603210) (lf 155032951603210)) (lf 109964384813188) (lf 16577781943) (lf 1026920777309929516)) (node (node (lf 11476967587) (lf 1153022669072302092) (lf 11476967587) (lf 11476967587)) (lf 1728595) (lf 3178773) (lf 1026938374999277622))) (node (node (node (lf 204817) (lf 1035953273251348580) (lf 204817) (lf 204817)) (node (lf 1466419) (lf 140750106083354) (lf 1466419) (lf 1466419)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 10134659219) (lf 124809334931478) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 990906279042613296) (lf 12416639145) (lf 12416639145)) (lf 141303419117745) (lf 14362386516)) (node (node (lf 12684845205) (lf 124808529936464) (lf 12684845205) (lf 12684845205)) (lf 4899528773) (lf 1153056760913527000) (lf 14630420524)) (node (node (lf 1026919682362613892) (lf 990888684574605326) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1108004270019068054) (lf 3277089) (lf 123157785182266))) (node (node (node (lf 1646745) (lf 1022408384273760268) (lf 1646745) (lf 1646745)) (node (lf 11363716797751741530148) (lf 1153025968949411872) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 16175145129) (lf 8926167084)) (node (node (lf 810731505810817156) (lf 1022418281220735008) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 140750777450566) (lf 139100906021045) (lf 139100906021045)) (lf 2007251) (lf 131955757719664)) (node (node (lf 990879889287708812) (lf 1022431477910601798) (lf 990879889287708812) (lf 990879889287708812)) (lf 15638012101) (lf 141304224719037) (lf 1135032458745249836)) (node (node (lf 3288670245) (lf 846761402273316884) (lf 3288670245) (lf 3288670245)) (lf 121510733373595) (lf 3178809) (lf 1035951072080609338)))) (node (node (node (node (lf 1335429) (lf 1035953265466703948) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 8560145015501272629268) (lf 1532075) (lf 1532075)) (lf 141302345375905) (lf 3211609)) (node (node (lf 1187983) (lf 1022425976594284558) (lf 1187983) (lf 1187983)) (node (lf 34638441930791) (lf 8560118002699601379364) (lf 34638441930791) (lf 34638441930791)) (lf 8389533805) (lf 1080962875541815348)) (node (node (lf 5973155865) (lf 1022413883576811558) (lf 5973155865) (lf 5973155865)) (node (lf 175925618933792) (lf 1153035867104346182) (lf 175925618933792) (lf 175925618933792)) (lf 2007269) (lf 1080990363332509798)) (node (node (lf 104463940632718) (lf 7674512144379207122956) (lf 104463940632718) (lf 104463940632718)) (lf 7583965261) (lf 3227913) (lf 837769591886659638))) (node (node (node (lf 1220741) (lf 138553096585340) (lf 1220741) (lf 1220741)) (node (lf 855780697633505422) (lf 972880883672088598) (lf 855780697633505422) (lf 855780697633505422)) (lf 107598678076771388835266596) (lf 3375473)) (node (node (lf 14026940559) (lf 140752723279892) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 990893084902883376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1974385) (lf 1080966174076698682)) (node (node (lf 1794203) (lf 140752723509296) (lf 1794203) (lf 1794203)) (lf 125357748953220) (lf 16577798361) (lf 119859250151468)) (node (node (lf 8338730055520019054755) (lf 8560172032700990390284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698569923) (lf 3326229) (lf 123159933534262))) (node (node (node (lf 1187975) (lf 1135033564565307494) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 1044956070164627482) (lf 12282405043) (lf 12282405043)) (lf 13282128667113555558440) (lf 3539325)) (node (node (lf 10403111059) (lf 1022407285701640218) (lf 10403111059) (lf 10403111059)) (node (lf 833265998702641304) (lf 1153049059767681072) (lf 833265998702641304) (lf 833265998702641304)) (lf 9445818464107209818288) (lf 15033475156)) (node (node (lf 14832607387) (lf 17181728956) (lf 14832607387) (lf 14832607387)) (lf 5436416069) (lf 1153056760108089528) (lf 14631485484)) (node (node (lf 12282306727) (lf 120958896685070) (lf 12282306727) (lf 12282306727)) (lf 1549287205720621080) (lf 3211559) (lf 1026922976333430842))) (node (node (node (lf 1006739467) (lf 1022421578413490188) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 1153035864554209312) (lf 101716973740181) (lf 101716973740181)) (lf 1958125) (lf 125353251864620)) (node (node (lf 12282175639) (lf 1022431475360464928) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 120960776110168) (lf 1564735) (lf 1564735)) (lf 2023635) (lf 125358956388452)) (node (node (lf 990895282853150860) (lf 140754334302278) (lf 990895282853150860) (lf 990895282853150860)) (lf 8560262142083443769540) (lf 9445872513900345131228) (lf 117659824390196)) (node (node (lf 7046832169) (lf 1153009475469443092) (lf 7046832169) (lf 7046832169)) (lf 1126020867820175514) (lf 3473723) (lf 15033073740)))) (node (node (node (node (lf 1204363) (lf 125358956118100) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1044956069761974292) (lf 26941055082509) (lf 26941055082509)) (lf 1153045214162190496) (lf 3318163)) (node (node (lf 2214731791) (lf 140752723230734) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 990896382632509476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315693645) (lf 100064484294710)) (node (node (lf 12416393365) (lf 1022435873809694758) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 140752254074968) (lf 14161584323) (lf 14161584323)) (lf 16443547829) (lf 98961147199532)) (node (node (lf 1319057) (lf 7674566187574735667212) (lf 1319057) (lf 1319057)) (lf 132506252353737) (lf 3195149) (lf 9297996782744185028662))) (node (node (node (lf 188423) (lf 1035953272982913124) (lf 188423) (lf 188423)) (node (lf 1071961176731336846) (lf 1044956069896192022) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 9003056068993060733092) (lf 3539313)) (node (node (lf 14027071633) (lf 1022408384944848918) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 972880885416919088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1657386792527724592) (lf 5637767175)) (node (node (lf 14698373275) (lf 1022431476971077688) (lf 14698373275) (lf 14698373275)) (lf 127008023060679) (lf 17248985273) (lf 5637767212)) (node (node (lf 55528894341157) (lf 140752253452300) (lf 55528894341157) (lf 55528894341157)) (lf 48933972254741) (lf 3277079) (lf 1135026965079621686))) (node (node (node (lf 1187973) (lf 1135033564967960678) (lf 1187973) (lf 1187973)) (node (lf 12550856883) (lf 7305658338692754096160) (lf 12550856883) (lf 12550856883)) (lf 16175145191) (lf 3441023)) (node (node (lf 14161240211) (lf 1022424877887946778) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 990899682509619256) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 958515) (lf 131950321729620)) (node (node (lf 12684894349) (lf 140754334236734) (lf 12684894349) (lf 12684894349)) (lf 7047094345) (lf 2056379) (lf 125358956118060)) (node (node (lf 15503515811) (lf 990906276760911886) (lf 15503515811) (lf 15503515811)) (lf 15101272279) (lf 3440941) (lf 1035945574522470458))) (node (node (node (lf 9597722763) (lf 1022435872064864268) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 1153049058693939232) (lf 103916265447573) (lf 103916265447573)) (lf 1941675) (lf 131948911886343)) (node (node (lf 14429905047) (lf 140752723378208) (lf 14429905047) (lf 14429905047)) (node (lf 4228341815) (lf 140753059151976) (lf 4228341815) (lf 4228341815)) (lf 1859795) (lf 138553095847943)) (node (node (lf 10805764239) (lf 140752723771472) (lf 10805764239) (lf 10805764239)) (lf 14698504387) (lf 25636552766) (lf 123157382594612)) (node (node (lf 12416524455) (lf 6789194534027151147028) (lf 12416524455) (lf 12416524455)) (lf 16980353243) (lf 3408193) (lf 138546787287116)))) (node (node (node (node (lf 1597587) (lf 125359358771284) (lf 1597587) (lf 1597587)) (node (lf 11879669903) (lf 1153006177068728342) (lf 11879669903) (lf 11879669903)) (lf 1876195) (lf 3457381)) (node (node (lf 3288473613) (lf 1022413882368851988) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1044956070835716132) (lf 101717107957911) (lf 101717107957911)) (lf 7315497005) (lf 1080963975053443126)) (node (node (lf 14564139161) (lf 124807187660848) (lf 14564139161) (lf 14564139161)) (lf 8338874188302428700867) (lf 2023655) (lf 100061195714604)) (node (node (lf 15100813465) (lf 7674638245168773726220) (lf 15100813465) (lf 15100813465)) (lf 131955422724240) (lf 3162383) (lf 119858981929014))) (node (node (node (lf 1237127) (lf 125359359737956) (lf 1237127) (lf 1237127)) (node (lf 11216124826914660876304) (lf 846773497304055834) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 13208400238713586335814) (lf 3449251)) (node (node (lf 1543675923) (lf 1022424877619511318) (lf 1543675923) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 1153025970023153712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 141303419347121) (lf 15033491532)) (node (node (lf 14698373275) (lf 140752723574840) (lf 14698373275) (lf 14698373275)) (lf 8486466154191170060422) (lf 17248887001) (lf 126450682921004)) (node (node (lf 810740302977712260) (lf 6493974567954688507918) (lf 810740302977712260) (lf 810740302977712260)) (lf 135804250415255) (lf 3277083) (lf 8486529194683838267446))) (node (node (node (lf 1253521) (lf 1022399588180606988) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 990893083829141536) (lf 12550824083) (lf 12550824083)) (lf 15638257833) (lf 100064484048940)) (node (node (lf 10182981044251920580612) (lf 140752723329050) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 140752253812792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13651122103079349665842) (lf 15034138759)) (node (node (lf 14832279693) (lf 124809335308356) (lf 14832279693) (lf 14832279693)) (lf 14564270279) (lf 25502392436) (lf 131956428636204)) (node (node (lf 2751782949) (lf 5903633724897170210836) (lf 2751782949) (lf 2751782949)) (lf 15101272217) (lf 3424565) (lf 1026940574290968634))) (node (node (node (lf 10403045515) (lf 140754333827084) (lf 10403045515) (lf 10403045515)) (node (lf 103915996881045) (lf 7674638258362913259556) (lf 103915996881045) (lf 103915996881045)) (lf 1958059) (lf 837768495663366196)) (node (node (lf 2214797335) (lf 1022418281489170468) (lf 2214797335) (lf 2214797335)) (node (lf 1564855) (lf 1044956072580546622) (lf 1564855) (lf 1564855)) (lf 2007157) (lf 131956428808304)) (node (node (lf 12819062935) (lf 140754334449752) (lf 12819062935) (lf 12819062935)) (lf 44535388872717) (lf 141304157569248) (lf 123159933517876)) (node (node (lf 15637749925) (lf 7305739396888977145876) (lf 15637749925) (lf 15637749925)) (lf 141302345474265) (lf 3260741) (lf 138552827412556))))) (node (node (node (node (node (lf 548883) (lf 126458870415436) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 972880883537870868) (lf 1400875) (lf 1400875)) (lf 141302345441489) (lf 3457357)) (node (node (lf 9887797105876965343236) (lf 1022413881966198798) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857884217955877012) (lf 846777896021721124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9224444023323630321834) (lf 1026919680013271092)) (node (node (lf 5972893717) (lf 1044959919126413348) (lf 5972893717) (lf 5972893717)) (node (lf 175926021652528) (lf 8560226106682844512324) (lf 175926021652528) (lf 175926021652528)) (lf 7852564533) (lf 1035953267681312868)) (node (node (lf 104464343318678) (lf 140754334580840) (lf 104464343318678) (lf 104464343318678)) (lf 614471) (lf 3383707) (lf 1026943872423198772))) (node (node (node (lf 303109) (lf 15034171606) (lf 303109) (lf 303109)) (node (lf 16040468623) (lf 990888685111476246) (lf 16040468623) (lf 16040468623)) (lf 57731139018789) (lf 3391851)) (node (node (lf 9731956877) (lf 1022435872601735188) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 8560118003799113007142) (lf 135802102669479) (lf 135802102669479)) (lf 16175194343) (lf 1026922978548154426)) (node (node (lf 1269907) (lf 1022435874480783408) (lf 1269907) (lf 1269907)) (lf 1026930679425286276) (lf 16577650871) (lf 1035927976698888236)) (node (node (lf 12013838499) (lf 140750105968652) (lf 12013838499) (lf 12013838499)) (lf 14698602707) (lf 3195157) (lf 1035945574254034998))) (node (node (node (lf 335889) (lf 1080989269525135460) (lf 335889) (lf 335889)) (node (lf 3691421747) (lf 1153029267081691162) (lf 3691421747) (lf 3691421747)) (lf 1908841) (lf 3416479)) (node (node (lf 10403094675) (lf 140752723296278) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 1153035865627951152) (lf 12416639129) (lf 12416639129)) (lf 9445818464107210014928) (lf 14362402900)) (node (node (lf 14832328853) (lf 124809066807384) (lf 14832328853) (lf 14832328853)) (lf 5436416071) (lf 1153056760913526968) (lf 15033073708)) (node (node (lf 1368103) (lf 1153018271159943182) (lf 1368103) (lf 1368103)) (lf 9076770979996205891734) (lf 3178789) (lf 1026922976333365306))) (node (node (node (lf 1646761) (lf 1022413881831981068) (lf 1646761) (lf 1646761)) (node (lf 11363716797751741530132) (lf 990899680899006496) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8855486620552901755048) (lf 14362386476)) (node (node (lf 1237015) (lf 124807187529760) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 972891881338503248) (lf 16980091067) (lf 16980091067)) (lf 2007219) (lf 138552827486332)) (node (node (lf 990895282853200020) (lf 1022435875957178438) (lf 990895282853200020) (lf 990895282853200020)) (lf 14564335817) (lf 141304224653501) (lf 981884786404933684)) (node (node (lf 3825541157) (lf 6789122476433113088020) (lf 3825541157) (lf 3825541157)) (lf 120410684874907) (lf 3359035) (lf 1080987068354396218)))) (node (node (node (node (lf 1597573) (lf 15034138708) (lf 1597573) (lf 1597573)) (node (lf 1400971) (lf 990899680093700116) (lf 1400971) (lf 1400971)) (lf 1013430876934635680) (lf 3227993)) (node (node (lf 1171595) (lf 1022431474152505358) (lf 1171595) (lf 1171595)) (node (lf 34638441930775) (lf 1153022670682914852) (lf 34638441930775) (lf 34638441930775)) (lf 7584194637) (lf 1135006071070359604)) (node (node (lf 10268893333) (lf 1022424878693253158) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1153049061244076102) (lf 4765294659) (lf 4765294659)) (lf 2007221) (lf 1135033558861054054)) (node (node (lf 1318945) (lf 846759202713157644) (lf 1318945) (lf 1318945)) (lf 7583965201) (lf 3260681) (lf 963872587052957750))) (node (node (node (lf 1351813) (lf 126458871332966) (lf 1351813) (lf 1351813)) (node (lf 1071961176731369638) (lf 140750106050582) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 128108474179749) (lf 3408241)) (node (node (lf 11879456909) (lf 140754333892628) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 8560118009296671146032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129454063665) (lf 1135009369000722437)) (node (node (lf 12550627475) (lf 140754334122032) (lf 12550627475) (lf 12550627475)) (lf 1630279) (lf 16577798329) (lf 123157785034796)) (node (node (lf 1351717) (lf 990906276626694156) (lf 1351717) (lf 1351717)) (lf 14698569875) (lf 3162391) (lf 1026940574022533174))) (node (node (node (lf 1253511) (lf 1135039062123446384) (lf 1253511) (lf 1253511)) (node (lf 12550840499) (lf 140752253567002) (lf 12550840499) (lf 12550840499)) (lf 13282160193960214593576) (lf 3359103)) (node (node (lf 12013723795) (lf 1022413882771505178) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 140750106329144) (lf 1531963) (lf 1531963)) (lf 9445818464106941382832) (lf 15033491540)) (node (node (lf 10805747853) (lf 17181925564) (lf 10805747853) (lf 10805747853)) (lf 5973286981) (lf 1153055660596461752) (lf 15034138668)) (node (node (lf 15503532199) (lf 140750105985038) (lf 15503532199) (lf 15503532199)) (lf 1549287205720621080) (lf 3227943) (lf 1080966172667183162))) (node (node (node (lf 1812045835) (lf 1022424876948422668) (lf 1812045835) (lf 1812045835)) (node (lf 103915996995749) (lf 1153040262600785952) (lf 103915996995749) (lf 103915996995749)) (lf 1941731) (lf 125353386082348)) (node (node (lf 14429659287) (lf 1022435873407041568) (lf 14429659287) (lf 14429659287)) (node (lf 4228341815) (lf 1044953873423073368) (lf 4228341815) (lf 4228341815)) (lf 2023603) (lf 125358956404836)) (node (node (lf 10805797015) (lf 1022435876628267088) (lf 10805797015) (lf 10805797015)) (lf 1663051) (lf 9445872513900345131196) (lf 119858847645748)) (node (node (lf 7046897705) (lf 6493992585651732906004) (lf 7046897705) (lf 7046897705)) (lf 9224362949183415074970) (lf 3522875) (lf 125351037141068)))) (node (node (node (node (lf 1335435) (lf 126458467762260) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 140752253517844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9445746396616225063072) (lf 3375461)) (node (node (lf 3288473615) (lf 140754333843470) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 8560145024297365651492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693613) (lf 119858982330422)) (node (node (lf 14563877013) (lf 1044959919260631078) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 140753059414120) (lf 13624729795) (lf 13624729795)) (lf 974951) (lf 119858847449132)) (node (node (lf 1843361) (lf 990879888347234316) (lf 1843361) (lf 1843361)) (lf 132506252353681) (lf 3244301) (lf 100061195894838))) (node (node (node (lf 319495) (lf 1080990368768327782) (lf 319495) (lf 319495)) (node (lf 1071961176328683662) (lf 140752253534230) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 9003074083391570215076) (lf 3424627)) (node (node (lf 14027202705) (lf 1022413882503069718) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 1044938479454978096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 141303419363537) (lf 14362386508)) (node (node (lf 12550627475) (lf 1022435875017654328) (lf 12550627475) (lf 12550627475)) (lf 127008023044291) (lf 16443580633) (lf 14361919532)) (node (node (lf 88255274414891845003001860) (lf 1153049057351761932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119311441748167) (lf 3293463) (lf 1026943872557416502))) (node (node (node (lf 1253509) (lf 1135039062526099568) (lf 1253509) (lf 1253509)) (node (lf 12282388643) (lf 7674638256163890004000) (lf 12282388643) (lf 12282388643)) (lf 132506789404873) (lf 3473791)) (node (node (lf 7748434236364146507923) (lf 1022431474957811738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 990906279579484216) (lf 105016045559963) (lf 105016045559963)) (lf 974947) (lf 138547391594580)) (node (node (lf 14832377997) (lf 1022425980218163268) (lf 14832377997) (lf 14832377997)) (lf 7047159881) (lf 2072701) (lf 131956025983020)) (node (node (lf 15503646887) (lf 1153035863346249742) (lf 15503646887) (lf 15503646887)) (lf 14564384969) (lf 3457325) (lf 1080981570796257338))) (node (node (node (lf 10403029131) (lf 124809334849548) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 6789194542823244169252) (lf 101716973625493) (lf 101716973625493)) (lf 1958115) (lf 138547391594540)) (node (node (lf 7896026202252887867526) (lf 140754333990944) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325111) (lf 1153029269497610302) (lf 12819325111) (lf 12819325111)) (lf 1859763) (lf 125359359041636)) (node (node (lf 12819112087) (lf 140754334384208) (lf 12819112087) (lf 12819112087)) (lf 14698504331) (lf 17249050865) (lf 1080962874132299828)) (node (node (lf 15637749927) (lf 7674638249566820237332) (lf 15637749927) (lf 15637749927)) (lf 16980386013) (lf 3473729) (lf 15034138700)))) (node (node (node (node (lf 1597603) (lf 126458870415444) (lf 1597603) (lf 1597603)) (node (lf 12819243175) (lf 6789122477532624715798) (lf 12819243175) (lf 12819243175)) (lf 1892579) (lf 3359079)) (node (node (lf 5435957261) (lf 1022418280415428628) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 140752253648932) (lf 105015777091751) (lf 105015777091751)) (lf 16175177957) (lf 1135007170581987382)) (node (node (lf 7969822190145161576596) (lf 1022421580829409328) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1613893) (lf 2023639) (lf 117659958427692)) (node (node (lf 15100813457) (lf 990888684440387596) (lf 15100813457) (lf 15100813457)) (lf 131956429430928) (lf 3211535) (lf 123157516812342))) (node (node (node (lf 1368199) (lf 126458871365734) (lf 1368199) (lf 1368199)) (node (lf 16174686377) (lf 7674638252865355120666) (lf 16174686377) (lf 16174686377)) (lf 13208400238713586335782) (lf 3187075)) (node (node (lf 1812111379) (lf 1022425977131155478) (lf 1812111379) (lf 1812111379)) (node (lf 101717107974313) (lf 1153029268558086192) (lf 101717107974313) (lf 101717107974313)) (lf 141303419314385) (lf 125353251864652)) (node (node (lf 10805797013) (lf 140754334187576) (lf 10805797013) (lf 10805797013)) (lf 1035945575462789254) (lf 17248886969) (lf 131948912148524)) (node (node (lf 1026913085091496068) (lf 7674566188674247294990) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 118211661586583) (lf 3178785) (lf 102260219150394))) (node (node (node (lf 1384593) (lf 1022401787203895308) (lf 1384593) (lf 1384593)) (node (lf 6863008549520194945170) (lf 1153022670414479392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16175145189) (lf 102263507337260)) (node (node (lf 83418980840614172431630340) (lf 1022407286104293408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 140750240579646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2023669) (lf 125358687952996)) (node (node (lf 14832607381) (lf 1044959921273897028) (lf 14832607381) (lf 14832607381)) (lf 15638012103) (lf 25502392428) (lf 138553498501164)) (node (node (lf 3288670247) (lf 6789077440436839301140) (lf 3288670247) (lf 3288670247)) (lf 1008925627905540248) (lf 3473717) (lf 1035947773545726010))) (node (node (node (lf 13624270987) (lf 1022399588314824718) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 7969786163542802956324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1859787) (lf 98964972601396)) (node (node (lf 3825410071) (lf 124807187562532) (lf 3825410071) (lf 3825410071)) (node (lf 4228325425) (lf 140752253861950) (lf 4228325425) (lf 4228325425)) (lf 8389566565) (lf 138553498501125)) (node (node (lf 12819062927) (lf 127558584336488) (lf 12819062927) (lf 12819062927)) (lf 12249124497688531386436) (lf 3293443) (lf 1026940573888315444)) (node (node (lf 12416589993) (lf 7674674278363839266836) (lf 12416589993) (lf 12416589993)) (lf 123709890961569) (lf 3342661) (lf 15034171468))))))
set_option maxRecDepth 524288 in
private def p19419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186c31e85d48de7091c15d82948d7711f42664641805a00bc12682c30509183e0ee89168c132f54025458d806210c4385858d0a1e1b5c01786090d860c8454d46098d1e06d433b45f5894e110a2e4c39f0be5163638086e709e7147c1ea854488631074286845f086103e62e480f90bea154c35d86f3088e154c24186c889d318cc30e448389fe124c20c8321090610a2270c63b0b1a012a241c55b0727186c31e864881f313842748b6f0bea119423c80f9099a190449f8455095a25dc47b80a3178a15244be835302160e4c19f848312da02ac01c806916c20444457889711910e4e4bb897d06a613cc27483d10c1e18ec304839310fa120c1e380ab12c70444034487d96da258c1be887d130605844a74bc592ee2f741ec8bc500d12f764bb833f070225b25edc3bb0315261e5e483d0927f1c443558548912f02f41e880eb0c1616be31f85ae8ddf0f7403446ab82321aaa320c03b0082120e4bb896d0706225a07cc5f516de1bbc27484e1127e15242618465090601a45b080f90232044445788f70c8223222c7c58f0095190601a892f01422d9c2d9c191130e16ca1e9c3d301ba18342d3c6410b4d1bbe1cb86ee87a70d3c1e94bd58f8e162a49fc4c30a862f6c05a893f17aa24ba5edc5430986119449f892f090601a408d8bd5860a23da241c4790076120c5ea4b67817a03aa2cacb670b292f661cb806897af00ec5eac03f04612f4e31e85e297a318f431b84dc979f18ec3074bcd8b7e167631f859c9793183c4c3c63b0b85246617882f30f29242e1048b788f8f19042ca471182361aae05980688beb17245b784f109d211e427084c9098e151c3e381ff016e17d4355806916ae010422189190e2117d62fa86ab805e00c44c3890b084e258a2fac0b709c213a42a381ff04721f1c0348b5708f213c42748443008213fc24984e10a8e0ae42aa89190d560bc418385f50ab524664c38919087625b25dfc46509912dbe274847909c2118c263882586ce15122e4c5c9129d1f1e27484e10a8a04742a345c996de138427485c90a8e118c2328549177e11e449f87c7104a13345e483d50ddd2f265e68bc90dc201a25e4c977178b02ac1c288969787165432085b0904b130c182892e8f8f138427485c917861522377c9830aa60fe2376c6ef0dda01a22e4c5c90a8611542318bbf178a1f1c4128b6f91ee05644c1482592fa20944c1815f115e0ed44b1832d80620cb2412c92f0aaa1f3441283030bd22e5a2c7c58f01ba18ac2d5480d87a6012c5b786108f8f2f245df85c909862f3411c845508c60ae4196887d12ee15544b1837d101a1f1c1788b25172d2f364bb80310056258c43e837d0d7d17265df84e908f2138426484c70a8a02dc1b3811d130e07fc2aa82eb04c209cc48581e90b9225545e682f10d4d2f36241847916ae01a45e5c03b046d1726111821f112e24640d085c910fa2f260b089828b9300cc011806d0126022c0db85a10c7617225dfc555177e0baa5e3c0ad00d12f162a988489787154c1ee83f913052c965928306978304740344bbf89e213a4287845f0a8e09cc21942d584120b525dec4a904652eee1d3831906712ee62fd85ee976f18cc3104b7b88d62dec2f64bb58c9e179c26cc57509b20b425d9c4b3047208ba5bcc2ef16f12ec623f84f507dd16ee31f85ba975f17145d6cb6f00952eae07680688b0f161c2e94ba98c5211aa5d3c4a9045d2e462aa84f904b609745c883f08c8b155432283ea974b15541f9813507da0fac242864589f20b822c1c5830c892e8e1c684b4974308342434b9f82562e7a2fac6450c8e17d25cfc55504aa0be416d4b9d8aaa0bec1704b9b8aaa04f45c54b998a4e03d415b43c9893215621e1c3c909da0f0a2acc55916fe2e5e28b85748ac712642808562972b07dc0f884328c4b161c312846a970b15545c24b9386ee2e461ba8020971f08ec2594b8d8842108c0104b8b874e0fc2303c6330c0d2e2632286470c5d2e1e591862c970b0b9c2b94b83847612d25c0c41d0a22128c2194b7f96e6193a5bec4f907952dee319862896f3092c1684b77874e149c07a83ca96eb04ac1704b738ca2190a5b8c0c501c92dbe315858e96db0c4419d4b6b805e07c40d181c085130a84166427f84fe139c1444b698b4e2d9e32085c081970e9c1f540c98196032427d4b65849e0b625b1c24d05612c6e2928b1a96c300b408a806896bf068c0df4b5d8a1e0a0a193c41d08420c9a5adc31706712d66015808896af00fc0fa806896ab01041af806894eb29d42578a6c96a7143c1434b51829e0554143400d807e076400680688c0318fc30045618b0e190c2b04b4f86d201a25a6c05d07bd2d2e09c813b00412d261d3855307e20dd419d439f8ca2179a1ccc39900c20e7a59cc0f503192c7658e83f08bd3193c32985870b06190c2f4855d09aa2ce2595c4190a0e125c5954b4781ea0f125a2c24f050d2d0e0c3822303092d0620e8430967f16cc31d85a0967b0824596c2f1165917e632c83090b0b16142fc4b3b86c6151259cc55f166f11a41684b358a062cce24d855a9663194c597c6470bd12cb612482d0965706d42164b2988d2156a313c46b0ca6191c3134b2786220d642868328964b17cc591c6510c9d2c8624d855e963f0fbc27c82de963b0eb41d780209637107c25581d708892c6602e80630485) (ReplayFast.packedGroup 6 0x154c1f443ef8aa60fba2b8c5510ae106b621181ac863b108418e4445883e111207bc03d01ed039601680e4886710742194435883a10d2221c41f0885110620f8440837b00bc0de41c5805e07120e0c02f0381070e01781c2864b00c4192432b80620caa194c03106510b662aa82d885b7155416d42dd8aaa0b7216fc55505bd10de20e84368ae715442b9456f8aa215ba2b6c5510ad910c624f8430952b154c5d8432780620c9a548c031164d2a3e02580db0b4e162a543c33d08420c6427d4a5389f6035c04043ab87520eac010408189020202177c10700520bba040c47f01022e324beca61159e0c1455c408982da059c03b808892ef0c5c19d496d89c613ac2a24561883e075c2b048c98a1a1074219854703f6187244bc50d08be151241cc497036a085a2a6c54d0ddf01041e1468b8a2e20e230dc2c70c35153e07783d90a9d153628f83c30a9a0f122a7c51f07860f141ad854d86320cea26fc54d09be153a328c3db0ddd193e08981110a9118762a28547023a0b3230dc2c500d117be2908465058a151a2f3c03d007e0ada2efc521058e03b415845878b0e179a2eac4190c2e176c2158265088e0ae42a3446b89fe124c2ad443d883e1582006c43d006210c42ea800d0d4e1a1c336820905e218a434c8519074b2de42f785fb0cb215d2006c00d0baa00c4218849309fe156c321865108d618a430d83a505e60bc434843a5892613fc2ad86430ca2179c01780310ab22a642ef84550749186e2ad86430ca2179c018843105da15642ef841f0a3a225a2efc61b0ce2242c354446b8c9e179c2ea843d0cfa196c175820916f20bc456f86790a4211aa2eac637001a10f401884310d0e124c27f85df0a3a148434585d50cf1177e00680f9087a083401884310d0e13fc249855b0c861944327846b16ea015c02c84e704aa19e416682f30a8e2e5c22a868a88d70bb45cb868b083e225a21ec26108d610f4175894c88d70034130805700b210f4175846b059a2322235c0310862148423585df0d4e0bc456f45df805e2a4c56f81b505e2197a2ebc5df0b1b18cc2eb446b8a0600c421882ed112e11ac281802f0926156454981b50ce110f607c820d087a0bec2c684ef16e9163602b826100b20b3401884310b1a1a6415d82f315a5163602b826100b20b34106800d006210c407c858d0a8e139c5ba458d8926140c2ad864b0c66187420c844708aa10ac2c681b511ef0bcc32e446b88d619b244bc4a908aa110c10f83d28b1b140c2498559005e19c444b858c919300b401788af9526282c1318ace912f0aec0da8a8e887b083407c843c8e1f2f4c3244641914223fc13189308c6f0b8c30fc02d005e143c5a2461b8d3213fc2c645e38b76048a2eac2f30ab1163634c869b092615622b0c4550a3a17d2235c49b0ab21c121e9c455094e13221d8c55b16e62ed21d2cb01084e2bda1c3c5610bcd0bbe1da83d2852f071c117400d801a13dc271858d08aa1c3c223803108621c2c016802f01f219dc14b869f0a360bbc3478287050a150c36b838705c61ac21c3c505092e1064485824b0bce17ac328863d0c2e18dc21484dd07660ec445342ef836a175214bc677090213dc271802f0c821a3c0da88ff070e0baa006c03108621c2c254846b0b1a1154387802f01f2003414b868f0a1e0e94320869f0bc61ac41778a9102b22a5214bc677092e111c20c85070baa10ac34f8617052e194411c85e70c3e193c28b843f038e186c1178207041a2cb4358461b85da2e5a2f1c20d049e186c5b243a58b1a1154387850f0c821a7c33b82ed0bc60e9243ec25f09f518a628786408c370504170446b806210c438586770b1a111c01780f9001a11ac34f85d50d1e186c44b86b105de2a62310c5d3042d186e01884310e1616342238677001a11ac34f849708320bec358890b0bce194430b88af0855178e016802f049e0b8c14345d5892e10642838247057610ac29cc2650a5f187431985de88d70034254858d08aa1c3c01884310e16002c00780f9052e11ac12a820d05ee0b84243813d06f111ae017846b0c820bac549446b8a1e14e41758a53060a2a1a14bc677092e111c20c82970c821a3c283842b0c3618f42ea8217040e0824358843d84aa0e1e17b8b74852f148424b84470832139c27e85390856185c30d86510c7a187c2ea821704121ac417b82af0a2e071c21f400d8cee12a42c684550e1e00c4218870b00ae0154016802f00b2016c07c81b50d1e143c320869f001a0e1c14b8285049e0bcc1d2c6b112160cbe2f785fb0cb22e5a14bc677036a1a3c28786410d3e146c22384190572150c29782f3074a08bc10686b10496242c2f685eb0c6618f431085e3087a0a5c19780e707861b9a1d2c51b0cee06d43478497005a0bec358824b1216179c2f586510c7a185c31b86d70832141421484dd074a0ecc1d884fb04d2281a1c3c58d08aa1c3c01884310e1619dc0da868f0a1e190434f851b092e12a42238419005a00bc07c887d050a093c3588209121617b431986210c5210f41c3846a90fb06d4347850f0c821a7c38784470572150c29782f310fa22be28286d690fb1a7c0da868f0a36125c20c887d112e1ac4125890b0bda17ac319863d0c42178c31b843d052e137419780e7074a0f1c3734897841a0b8c5b2487d84360bec24386b106de08245bd890a8e03)) (q (ReplayFast.packedGroup 6 0x121a64cc0b100f62d6264bc0bf04c6036a5e4c19117920f325a6c0611699325610181fb0865301607d8c0496d306445b480dc96f70d645bd4b4f816e2d3a649c369073932461b08324991f01cc045494186022502646c3031239322e48e83051261322603e8b8c990f0b0c6274c85807a00fc26d4c81824e3202641c03d019a32060948b8c98ff02544474c7d82f2254263dc899020e23ba074c0fb017a03a263cc4eb09ee05e40ba82b698e7088c4454c6f98de257c1a689728c1f31cc3078906914f042c08188a698ef026c63ac06f01092ffe20e842317fd31ce0f481e311f131c60148027120131be1aa835112b10386070858898db026c051887281c3169c070492b804a00a4451491784ee313a486c90d1256077c48b490d83da078c4864c6b89862db2634c0bf05dd319e4b884af125116562ca8190989f10742118c4e90d324d4499837d10d1319621388e898c703f407548bf807200d445f4c6189d613d420f842106760f1a62fc41d084607f40e04c5d92c20ed44bd4c5b91d20ed4477493b920e22ac131893a98b3107420f805300a2119a62bc8fd084e24ca62ac8f112720c144944c5381620e8a5b7c0b10735209627584e306d2209209dc4eb09c62dba09cc13b02722e32628c4eb09ea00f402083cb0db9313e0fd81c0989b141c2138264989723d449e83051259312620e841f00ca018c2334c4782260eec07b4c45816a0e6a194c3110651272e4e383051395310e2e085a701b531060fa81d8968b043c5a24c3f834606f261ec43703fa2d0261dc52b0a6a13ea0c6c03d0076063261cc13d172204f410982e0972313e45c84213890a08441098638986f14642ba41c583f60712268c4a708aa131a267c4d108da133a61acb3317122e3a5c8c3f106ee2e42619c3a707812f962908be48963111c2584b9b973604f424282e097cb15545f24c3188922e3a10bc23b042d30be2918440971f12445c744dd97f6091c26e4c2d862a0c9418883c096770cb41b28b3a985707f40e24c2986ca0cb22e4c5c9060d309e12684fa984b082416845fd8bfa18ba141c25301c60a0a068c52105862d8a006c465001a01a2067c0f701a2033c27d4c2384160754255822e81bf0ed405e80de9843094412b82cc8b5b0d1418780dd0b5a0c8a608c5c3032117c628a84368b9717642dc423d8096172c11e45c79822171a2cdc3230be2166a60fc0b707453076033806307bd16b62f885ac983702fc2c94c198696138260bc48d182b140c2ad4c13849a2fe25bec52701ea2df45cc45f78a4a12ac0eb8442856b17fc2fb42ad856a13bc1564c118b16072a5fbc0a717ed034e06984fa981f069c0e04c0d87f60f7a154c50d08650a76154829d09f5302e2178328981302fc06e4c078b4e0372602c0bd01ba16942d7862298071f1c2cf4bf181b62fc4075459380de021409285bb0b251366591839f09b1136e27b84eb0565135e26b86130bda195c26c44d789ae136c600c57516632cc41684bff83f207025fec1fb037d2fee12382bb04c92fe629082ae97ef01d45ac4bf5812e025452b49bd814602644de49f3804a00a401389f2889f012c2e8844e97e713fc2ac4bed84aa2fb25f8c5a70b61099e2ee82668a37091c28d4bdd841a2f725f7c1e9175910b624a842c97db0bdc10682e097c314845f04beb84aa0bdc16c4be983ae0ada5f3c4990abd0b6610682d897cb095427d4be18a1e2f82215c1b50a0e10aa5f1c5010ab92f86161854897bf06d4132473f89321cfa216c32108592f16171824f17892f761718b0085b70b8c16d4bd58a2a2d0216cc2e1029a0b625e8c07500411cfe24d873e8a37106c28d8bd085b7093c16d45e189c21682169c24b05a513762f084dc978b083416f4bb18a3a2ec25ddc4530a892ed627d8315862a0c925d8c45317292ea65bf855a972b12ac2204b8b834e06f25bdc31106712dd61ed845b0a892dce08a82cc96e3128c288856c96df0d741af8544963b128c58e4b6d8406119a5b3c2e305bd2d960ff82cc9693012c2c881c8885312542144b1f8b5e160258ec51116811aae173864787ee15c231fc4730ad918f628585468c7708042334429864210a22eac5070ba9153e027854e8c73154c58e463380822d22318c555163d10fe20d843e8c57149c5a34623806a2d9a30cc1ff0d550a2608882888c2b02bc1214429883210a206dc02501b506de01381b6864700a4191408580460212043c023010d03ae01a80ea81d300d407440df804a037a045c0330115072e01b81ca839300dc0e440e1804a038206ec02501b90cc601c83308bfb191c30c45fb8c5617f22ccc62b0b31168e31585a28b9f18ec2e745a98c7616a22f0c5fb0bc1184e3198ba88bff18cc31845dd8c7a17722f8c5f10bfd18162f886128bb317c430245d18c2a188a2e5c6150bb1164630a85d08b1718fc2e544dd8c721372025c591009516262c5804a8b03162402540098b0200222bfc57f001110ae20c842a885b10642164977808225da2fac41f0be903e62a880f896bf01045dd4b5b883a2e525a2c02d16e12cb60208b6c964f154c5c540cb8aa6032a580c55516c92bde0208b5a953307c45af41d9807e076219ec04106790d0602083408677010419d433980820ce219fc041067d06fe01781be87db154c1f643eb8aa60faa170c55505c10fc62a983f087d3) (q (ReplayFast.packedGroup 6 0x3ec5f84d83825a06125f8c0bd17e12e8e2478ba28ae30fd46b445138a2615c26afc03b030918fe1ab84e08b8f12a411841b78342171c0db452386fa34ea1f5c3eb07da139431f445784960bd46af44418a4612ac221433588ae148c2538335088136061f98d689aff04a404781889afb148c1e24515821e03da1b2c51506c930be6008ba8972b12ac617401380262e521c3c38705a135ee246855a972b013c0724b6183fe2d82133c2670c912d065a08cab172935e610483a49aef0834688c2e71a21184e10483710c252e6e09e8b91173535d638088389ae70e7c30b4d718a260ba42b74d6f89f2095c1ba83f09adb04cc1bb83f08c4b106c3124d6b840e2eca1b6c32b06d91e263c48770968f149c1d38b469a4f025c647425784ae349a6b4c12d01951e261c687888ba713642e94ad9806200b456c43659a360d921f4c3e9029a0fc2143c02f005a0a1a6b3c39f184933862538ce096730bf459c4ce188a233845a04d6598520cb41b084c69ac7285c58a83b51611358609e8b9c9abf30046734b8389222e0a69aca951a6a0fba6aec5250be9356e09a8bec96c70bf45b14ba189522e826accaf115c60ed45054d5789362ea21e1c3c507860ea419d4d5594e62b741828aca9aa704d416d4d35875a0ebc69a84869aa30d841964b1f963e03aa5cfc2e7173d35161b1832c9a3700c4017843686cb346c1b24d3187e60fac27684f9032e351417e818d1a620aba6a7c11501c9353609a8bc4975f064401b8bae9a9702840f68cb09a9311fc27d425385fa2eca128c25104a534961f98d249a8f333427d4aad95762ab26a2c02b005a05926a1c3dd07aa03da5b3c24f16cd350609683ec9a7f0e341bfc32106fd0be609e82f89a7b0d3c3084d2f860e0c241aa81ef014604246584445807e01042224abb9a5e2aea1c8c39109692f365e681909a7701bc04d859494c70bfc1828a629a7302fc06d4c43817e040c6214d378a2a10d22bfc5910afd2e4e12b8b9290fb007400f887c9a6b083c10580209a67112455b4d3183a6340a5f4c2fd17d134be1808a589a5b023405c4bab8312061c0468baa9a5704b41f54d29874e13ea693c259004134960cb812d1a4917262e48c249a4b061c0c48b450be32fdc0b24433818e03921bdc37b09690d962f883650865348e17d8bdc9a4302bc5ac4613893a184a189c31306f1347e1098b9105bd0b7617d82dc9a3b1474221408982da02bc0444d1b83760082580c2fb16012ec62868453176232ac21a4d19822e039268bc041066e0082618ca99045e08dc0fc8d0e8bfb122c2248c310bfa10aa68ac20104852fa62928be895b32b6450083b515a9344e05b82428c8b191424283ec96b72d6c0ec4d1182560b7210cc4910431343e05582429a1b04ac17c4c3d886e30f40de4d0b82562fb217cc25505f20b82684c2f3186d2e761068b9c9a0f0bc4179878c960308345804d058a322c8c2ba4b938416074c0d64af78bee2c6c1af8b5f15ee0fba129c4f904a62e4c1f84d0387e6340667f8b4b07d60fb41d78377004133fe1d6837507d133ee2458cfb0b0e309267ec23b193533ee0da8209042d2ece25585f703ae111c5d94ce785e2339a67ccb1b0bee0ce61af833899ef04b41f84cf589be10242674ba9975215d25ecc39517b130961248c24801b118c0064cf3891a339a1e7c107079d09b608a826c96d3040c5b44a8780822a1a1d2c5190749332e2468cca994b030c6524cf181fa064264bc105192d33be08080ea81bf040406f4b758a3a2dd2676c0af19b9336e0898cda838307f40e04c138586304a675c1f9037d2fd604c8bf4937b02944de473f891a1cfa21fc517087d188e07d862286b307fc30a432986b20ca2674c363064d03e623880f8965b0d645964a99805e2a621d2c2f50749189e20d8627172d33361298ccc99cf2ea461b4ce5832a064c0344ce38f3e158440f4ce19956110266fc747093a1fb2600c46918012f060ff8bc099bb07e41214cdb877a03da66cc06700c206fc00b8b5897ab06f45ea81be99af019c03084a9048533561ad8cd38a3a1102217c3d50785070621781c099a3147c1e54b4f84022d3a667c0b5074533361288020826302b41cd412f826204bc5c6437f86e20dfa665c23b16662e265c484b49993108420f84f509d60f0411ac35b067508b611a847d0459331e22985f6998b142c2b842d38ca62cbc1694cc3824a16ec2d24cc18f8e329a65fc49f086503562d08c8e81a70354069408780da024c043427b881209ea65ec1a1039132ee00a8b58997300a41a68bac996f0d740344cb3804603f46594cb58a6214ec06445958b2a021a308cbad0c220f42659c0a3006a32c65d685c5032132be2568398980f0074603460980de027c3048ca8980f0eec19c460d8b960cc21e7c3cf180e1832621cc4303210d961b28324995b01b40454cab86220d641924ca9813e0df40434ca780de021a652c0fd0b6716cc0754ca3840601a2622c1f5059930661ae833885470a8c14c84fa981300e460c4279834e097a005c00b002201a2135c27904d613ea13dc367188909b6072826d04f613ea03dc103181101e603c807b090d302e1b28c0a83e307c461f4ca180be019c5ac80190649163e012858e993f009408383530b1d327620383a289b30bc410484d89937146417982bb164a15d2113c21d044e) (ReplayFast.packedGroup 6 0x254464e8921051a21bc7038c72851b167c2f28951193a2484308834300b637f40ff8111051a0b3401e890f006e1734012841d084633ac48081a103ba0d640e58db112be10ec4ab835d06b6256c4ac810712561622703c59f1c0b024c65646119bfa07fc088803d00d205dc0c0802b11d2222c4378611195937f620f842100c202ac05b888b12b20e0c6f24c9d8bca254423b8481047206041184c7186a631bc2a1895a8bcb0bb423b84810bca08ba5a8c4af0a7e257a2f2c96103fe0444146890f006e009429f85e512be0b342a081e312b6041c2c4892b12b22d262628dde846b107c2108234925713dc20e842309c6028c04f88e910de33ac5a8428d921e24ac0f1828d12bd24ae14585cd190e32f448045e1854a0a2c07488bc857b00dc01a890f054a22f2146c53f12c104fe15e828d021203fc47488bd007a03140ba813e851b3814146892b03c236fc01b890118e206845a4428d9256078401b841d08460a4414688bd12a238340c0817d11d2222c46a8ceb021218446478c710bc124ae20e841f068625846fe834312be31bc6f480b7098a3272308c09518e50af615c8dbf057a0a4445e88a31202068427181051256078401b84eb1c0a25842f285810b16072c6fa895f0876255c308835d0a9518466e5861112b5179620e841f068617946fe895e8bcb0d0c6f4834b1b96255a15ec8a3020a078448081a104c607242c585e505792a3e05e8a8e9c0b07847038901034238144908e091c1623a42c58e0d0391382e70488e91c16222c0498e009c1b0a4414688bd02ee2542705ce0911d217947038901008a07841118951051a0af44a1826302a2228a704c301012a31cc4a84e079b7e2484702c0a1013a380e4748e0190de37fe0aa89429bfb080426084669bf7040c06d4df9860a2482543ca8712ad37de28385030ec917e62fc8b96910f0254050888692832504498413f805a04fa6fac4c11a29373e23b846f1b9e13326f1c41f084607cc0ec4bcb9bc600fc23b848105f62f2c6f1c4f71bc501f60168423084201f40638020870f08241c34d159b8e34526f9c41f084637c60fb81d89bdf107421184e319d60a026f6c06500ce0b32479c8f312c9238647088ea91e725cc21d891291c3238421d88f29bd709cc6274de986a20d5c4ad4db3822a36ca6f3c41f084631026f2c33b12ad378e0978b9c9bc313ac271861c9bbf07fc6894c5b98b622626eec98512c2109c484414f829e23ca6e4cdc9124d376e4568c6911b9233e63488ce98d7107420f836918d524fe29f820309d6107420f84e316da24fc6ea4d73885635cc6124dd988de138c2b781610ad9375e481886306fa24026eac47708de132c29f84cc9ba305246e84dd390d6250c1be894498bb3174456400d858e14fc00648df90c2238c10a88de91a3233c4688305119537465f682ea919b2334467821510bd373e05a800c9b9b24a4482821510ed23ee0f381eb11f512fe27584e30a9612fc2a441cd839a08126e5c41f08420eec19e4c6591f2109c48744db825e0b8216cc2d905d50ac627584f70562087c26d414f98ca237a09fc14f027e020254ac42308422a52132c24904c9372644e83b5124105ce27584f509ee13c4271817702e6294a6e3c41d083e3716030805f08cd366e20f84211b352a565a58a949b8712bc4964dc18a8e152c1ea857c855f13ac27b822304420aba645cc8b11cd36fe20e842319d5319e633897e8b0f082412483050602161c41c4dbd883a108c0df45d78492141c10481b51072175c1324dbb920a109c4ae432b883a10841954c89819a32226dcc36b08cd36de1b383a09b6b11d423e84c8978f0d9c5e34db384ea0b326d8c46308ca01a26d7c9d707122c32668c041007a0e9c6684dad80a6013c1ef4c0788aa334a5d2c35d180e311a379c51905e61bca360c03d00820f2a1e4c6d50a021b041e4870c8dfb36b409e8daf031a30e45d286fc9b5f0bec6d6c7e71b021f5a65bc12d164d2bb61818ade95c3010465b4a0995c228241da8aec9b57082424e86269aef0bec6bb4da98a06355a6d3c35b0679351e287855308fe0ddc6a34d498aa635241f84365875a0ebc23983649b4b03d45f44ce78ac60e4c2164b3189fe339a26ac20905e20ec61d88da509aa2cc26d2c57509a60ec26d1c2f5186d096e2508d70837f07f40df421184b608441704da1894215ba03bc07700412fce2498bf29a53154c6944d9f8a1e00bc01682849b3b04ac5b3436586ee0d9215ac2b50611366e1af833a8c672d1c5bb835d0c6536661798d569b2f02dc1ce44578a32115a5bfc2f10aea2dfc5f14d9588be133a6c9c35d0679361e059824299470da46514ba38af2361a3efc23b17451f563ef87d48fcb15ec44b47df8fbe1f92214c447085136461798cf28fbf36043ef4d8f996a03926c6c50b0ad934ae56489fb076a2afa537ca6914de0ed44f64ad386062b4a5d0c0e502c50b76106812b05b92de605e858e96532cbc2c18b2916f106de0ee81b68c6315545d0457387e634aa216c505085910a628284288857125c21542df87ea0b9c09a82df09ce15cc3184539892e10ac0da85389b17040c2c7431380fe0c4a1f5c3f7025a0faa6c4c367073536160328d84872302841c8451385d2144a6c3c3f716e1144e1fb85129a37128c68d45878b0e0b422b9c4730ae5361602e839c97e3)))) (q (q (ReplayFast.packedGroup 6 0x1d4021809d0126027c00488ed111e24941108913118213ac27a848109ee05e44a982b702e20a4c1e282e105e21e3a03ac07d0086027c04e89250126223c11089130076002447688c100ea13ac27a84f7083e138c073805b06d60d7447981791902254c15b8d4905261ec2073c41f08420cec27584f509ee138c0b883cb1a92209a03ec07506ce01f411a811b09d613d407340f181320c7c2138c6518ae0a4445940e787960f7a03ec36700ea010c04e80090122238c1d084c511e901d6021800900ea01f420483fb11e101f604f800911da102c4ba407589d613d41e28043001201f403a80e711de100c4bc40e7813a024c00480450092026420e841f01ce220447188eb0656088418788e106621fec41a86010642182c1e640e7881a100c4c040758086027c004807480fb010c04f8009024a01d60cb88ec808f0d6c630404390ee0024430815910d50026024809901360254073804718da2164195822110f2219411a8871061e10ec004885d0086217c06183310b96318a021c099046a21c4187807d10b6183431140098136011c0738c6d065621e404a88590442219411a88710876010c01d8c890011010e04c841d083e00bc382842710c50026004802d027e011c04d8095011e2162004c09b008e217c073809510b208844328c6d065621e411a8871087600ec04c848109ee107420f8dbf10c6109c004870504462e3443682e10faa03c417a87bc8013011c04d80e7012a2164110886510c6068404c8c6d065621e442d80bf046a21c421d830f00860124014806b001217641984047808e2fdc3024047808e039c19584eb09c617845a48544808f025403a8235111a0264073832b1126108c20e8ceb1106109c0158091083e0d9c023887f10ce221421d870717820ac444482910f79011e1b38099012a01d411a888d061e039c1958893084610746758883084e00ac0248091007a044c03481f3110a10ec02386030661011e02480470ba21132433c03f1bc62f04158407580ea02445ac432b86d20caa073c0a109ea13dc4438867007601d40158b8d123e039c494814b02ba035a48fc8b7125205846468181123d2486130841d0846098c0e18902922302fc5b4490f868e2eb2480c34b175923a620e8423121a33ac30748d59982162245fc88b054a22fa2c7c0bf0b1d230e2568242917b107420f84bf08cd04fe01e813e90cf028404d88669147042c07e88c2911700e401b891090df042449b4611979a323a302c0a318fd179624082328bc313ac271854a8b9b03ec5bc432b883a107c261863a854b0a946f34099865602622ddc9851b8625d22dccb3f0c45169601e80cd00ed021660180848b3b0d746e5459981d616e430283d0857b026c65242af89d613d4146c03d00820f1a11ec03b17a1050e2628c1e827f03145c640998132257203ec03b00f9049620f84211b4d026604c88a302be250a03bc423084200ac03b4099813224cc08280d909ee138c0a188d5017e0494130828501b636fc2d289210b3a04fc693888a827f026406c84f709c604941428dbf124224cc18282ff18fa23a2092c099126604944748df9024a23a404c8933047a04fc445423d8602088c4a8413f824a23a40a188d5017e02644998105047a036c2d2859d012a323a092c14311aa02fc04c8933020a08f406d85a50b760a3409f890f1bc60abc445807302490a3615e89010286235405f80991266041411e80db0b5616644908dff10de085414642bd883a108c0e1428d80de0274042423d813224cc20e842304c6070c4804143847a050c474423d813224cc180830512a2248410f813f121d02664a188bd01320a343e388d5047a21bc2e689210bc231ac15e895e8bc31784474828d11aa02fc04c85a70bca036a15ec28d0f8e235411e886f0b9a24842f088e901320af42f2c10704f6256a2e6c09d150e31d215ec5e111d2098462789010b9a026408c88d5047a21bc15e828d0f8e00940ff82cd0bca024c445822118f117960f48c75036a377c256844e8b9b02642f088e9016a235411e886f051a1f1c0248c75150e24840ff85cc8bc3235411e886f01320a343e38c77150e24840ff80b70b9b090c2628960847b235405f82bd01320a342d38dff11d2040c06d8261189e24042e6823d03ca07a44908c6b12bd173604c841f08420d0c2e6854312be0d2c6f245cd816200ac4ad8de90bca0d244af811112ae080c5aa42bd806e0af46f3890e847b026446a80bf051a169c474810301b609844a1823d124207fc6358359098a37846ec8dd0847b00944748103014232c204cc0250132243c01b85e10c2224840ef8b6b11d2040c4ac8b510b9a13842d0823d150e250c437814917ee2354647888a96a32d444b04b6b8c22248414685e10f8e38045438c7511aa050e0a1895c950f1074211821517fa2402308ca870c2223a2543c099121e178401b85cd004a040c6df890103ba32c2495c0bf1bf522f60a6895c8c23250c0ac895c8bc3256404f80a31c0502662e689590bc2029404c89210442222a2f0c5e11bce0a9445e80fb057a0a2c0128bad0b6a03a22f0c41d08461784490822111160e0c67589571202366c0f4895e8bc310740f2890116d609cc4a1428d8b620a342f08de6851b0a3445e85b10c4517961a184eb09ee13c420f84e312b60d246308a868b9b31c44ac428d8bca) (q (ReplayFast.packedGroup 6 0xe86012802313110cc62838209066214e417f8d7287270e1c53282ff14bd0e1e1828ad2867b009c5f742f9801e01a45e082010a8d0aa600780b7169e2f042a34297893e117c154428f801e00f44b142878776311c00e833c84ff0a3c074423d829a2b2a09bcc25036a0e7c2ea405b8a0e2f7a02cc50b0af2191a02ac987032100be250850b0aee15ba016c4a7180d00ae1908392801f00ac00786290b5a00b4282850105f200bc1c383a1049e17646cf803185720f22017c00f0c5235e417c402d80560a1c007824f083208f4016802f1af2096c356402f801e18a428783c30d3a15dc6d0402d805a00ac143800f049e106409b823d0c52015402c805b095a08ec214824308ce0be41e18d330d3500b60158287001e093c20c823d0c520154016802f006201641e68243084a08ec14b842905f20f0c55c827f156614fc2138ab688531064007802d005e0f2415c844c884b003c1e684390c5210946bc869c884b093c35683cd0d51096e2bb825a879b13bc2878577094211541e6863c883308f4007862908321a7a143c02b047a003c2878287078618dc17484199af21ac21e4c2f304762c9468443c3801e18a4174869e847b003c3148b330c8608f402b84d91a9a1a4211ec00f0c521a5c02bc5191b3100ae334800f0c52197401586770b5a140422b8d4d0cbd00ae00786290cba16b42ab81370cda00ac1e186730916342432b86071a7e1982007c23d0792003c33b802b87ea19a2007c02b047a11ac3218b2300ae015402c805b1a12003c32e43c9847a16b4015805700aa00b4018805900b60f24330865b0642339c507826315aa003c16643c9847a196c1e4802b00ae015402c805b08321094007869e884b147425585ad0a320bcc2ba86570caa13a45e986f3038e110c21486c28833106402b805500b2016c007823d0b5a015c02c82cd0cba0aec56c853d15b9106628583c90a3a08f402c85f70c3a15e433543c9847a0f0c015842500b2016c2338671047a196c11e83c300ae015402c805b001e08f4015805700b20b34339865d08920aec56d43c38cee0ece25083c2847b015c02a805900b6003c015823d079206d42d685050832015c02c82cd07661a4c2d6802f00620c846738a9b0aee1a7a1d9c5ad005a00bc01883b2879308f401581b5052e16b4282841900ae0154016802f0062016402d800f059a1a741d9c519057613744f883b315110a5e2d68055005a00bc0188059095a08ec1218a8514f629e44f783b5150229fc2b483fd0af908f6015805500b208f4347829704861a3411d867f0b5a00c41908abf0af21a1214bc05700aa016402d800f047a1a3c2858577094215bc33c8d79096108f601584970b5a141430186790a320bcc5d4402b8b5a00bc018802b0d0e04dc218850d086a1a3c34684470cb6140461a402b805619b42d6850900ae0154017803100b2016c09b850d086a114c2e686710cee144411e402b852e00ac09b85d919fa180c34f402b805618bc5978b3d052e1c2c28586a70dee15e4355402b852e0f2435f829707921c2c21b805700aa016402d849d00560f0c1fa86ec886f122425086bf00570154015803100b2090c384823b096a1bdc2bc8abf06fa26821e4c02f006204dc28684350bb2111c5c74297805e00c459a864b176e17fc21f83c90a1a0a5c21b43c9887e015c02a805900b61c2467e83c8887f015c02a803100b2016c21886010793003c34c429788ea11b42ab8055005e00c402c8243094a143421a8453088e2e3c1e4870d05da0a5c21f4393966a0e4c59545ad8b5a180e02c805700aa016c007460185e6126c59a85030c9215645e987050de6071c21e45d980621c2c21887128b9b00c433684310ce5172e01a85cc8b5b16b401780310d2a1b44218850d0daa10d42238665171e2e1c68445ad8b5a1b3434a85d90b9615e46c684a10cca1b542898cfd0d0117662d686cd08d60fdc36b45d18a3a11542a245cb88d61b5a2d6c6431646342434a4511801e23da258c2e70cf91136174827e885731345954409891a157a1e6c2690add0b7e10682de87430b9430f43878d4e04dc35842f98d3204dc34f408589360e1a03ec06d01260214656400f85f201f403486c900fa01a400782fd079a03d41b88b7707420cea1e6c2f900fa1b1403442f985fa01f4034800f05f203d41b883cd07420cec5bb86e8879b0f541b843c786760f2a1e1c5771b190e862fb81d70a860ab21b8c52701ea0f141e184f917d10cc66ba842a85f30be403e86b700d10be603e806905f200c419884310dc90cc609b86e7093200bc018838d06610be617c807d0db201a217cc07d00d20e8436f86e306e20c8424a866705f2189430b8b2b0c521a0a17cc20704120be435243a1801e33e2198c5630c9614342ff84b108690cbe2bc8d8c85eb149c287824d1a5109761908b2a847b12342ac41378a22346a073c32f1849020e01f803b090a11ec11b407d807600f403e82fd0316065c36e407d808200fc01e8527079613e417e82b680eb04dc12e8b9c8087010c004807500fa0584473407d801223c203ac04302ae05544a440458056108c210823c808700240228099063e010c04e807500fa011c09280e71246238c45b892902a622746e480bd0b5a020c3a140e781ce01f403a832b169225b2073c07d065601d42f0404789d613d402383c680fb) (ReplayFast.packedGroup 6 0x1d863b08aac90bf040c08489fe8ec312bc3b0485d93ee2aac1318a7c8b1f040c2c7485b97fe07e45c584fa8ff70094014802313151d560de8c0f0ea9179614d85e509f5028605087fa90b32c2c1a28b068d2f00e434b47118e22277407f89e690730e3438d4835895a1e223b0c303060a2b423a4c7650e911c2e3b0899a8143028438547fb8e16029404e89948fcb06a4155825e8f7b053c46f82d087870d1c1e147258e4a079c0f78a9c8f63108443e47a794b212bc5384495814606442e185c509c212541e1470781421c1a04bc0970e0d1c260818708812f029404b476583da07940f584d115191d8e11d807c8ec326b425789aa8e9313443a4475b8d36070c3aac42309f513460ed8c3f09a11d260f381ef15051cc64fa84af14051c9654581e915b51c6601f81f300d11c4e05f8c9e81c300940704711820a040c07d8a1e80e702fc039892a8d5300ec354470d948626841e48abe8017002c5ac46e794be29a43738a3b14da0414304470b8e16026c051899c8e17264c04f8a568d2314843484709821203f44ef470797ea26f44e1470583f207fc14247019562296c1808abc886b271c52d89fb086a290a37bc38d0e75025e04b89be894b129403c4697806626ea2fdc2150d2d109601c8900819b033407b43238b4e1092000c10300f6163c2d580010bf60c8a376c035004a1604374c5af0c4511e6256857c88e311e423885510afa14f42654609869a1822373c039006e2952268c4d10dce07b40ef8aa68dcf134455081e3155d13460f081ef03d62a8a003c1130cd9000e17783b50006001c26846e5934601f44e446e3962226d41be8b088dbf0e141c089d28db32dc46a245098a122ae2292c50f083e149461343d38a3a0f4a36bc119016a114a36ac20907611a0e01d86828da302c41b0839a8d9b042c5e446c9816e130c64946c5817a318a361c0bd079d1afe08d83de885b06d441c870108591a7e00b869e8d6f06a40ec46b1864214ba2b6c46f0ad91ab624e86988d57146428b87a68d5302ac03446a78d4e263405189888d4f027c04d89e88d4b00f401f82ac8d3f005412f469d807e07dc034469b834e070a34cc249026d14be02d852f16551a5e21382d08d2b1f9c349c38d0f8919ce5218a4b095e29422f5c385138113a64eb8e0513610a5628c8294885709246b98c25088e17b42f584df09d2177415c842a8cdf0fec6c4401d803a007c12f45d7941a098c568444f884e0d44227455d8ed2091c3c842d18aba1cc417d82d08abb1d6c2ae857907d61d522aec7650e9214042ae84570e49157617e82d088d3140c22b42d18cde1a543b287490a02175c178855d0c862c8c5cb876105a2075c60942d185e21a543b287490a0215743218b23172e1d841cf864b0bfe0b3c3ad85d70e320bac1248adf05a215ec103846917661d8a2d6cc13153216b22ebc7250bae1d8c34987190ce61d946fb84570cdf1cc433786968ce7175c33987628d272f7439886730d261d922ebc7250d2a1d9428c82f30aea194c2c18c170e32175c3988d530ea9175e2eb8b288d2b1a543ad46978cbe1d5234ac5790a2634943aa46938a322dfc3a446918a1e0b0c2a3467387660fdc3ad45db86ea19ca2ebc5010e910b4e1698da280bb017416645ad849a0b0c142433184920cc21bdc20904760bc426c821909ae18b41bd455f85e6146412585ad1802190c2af45d383fa080c142459b84e606f22ccc1010b31161e04f8ca689a332a41be859a88b3107428684fa888b0d6c09843d38a1611541e984d1088a18f42a28367023a0aa210cc2090476174c10c407980f22d620e8c1d108b23572283c3690745099628381b50b0e175c13283031ace176a347c49f08be132a346c45f098d1a1e28f83d50fc917a617885e90ae9066e1fb83b2833306640cd80688d0b032468c400f801e320209fc00f027d1a0e0078bc68d03003c644467f801e2f2a097c00f025d05ce00781728cfb003c49f4679801e2a5233bc00f1b6119ce0078d468ce3003c672466d801e2b82335c00f1a3d095e00782568cd3003c5cd4667801e35ba332c00f1a6919860078d168cbf003c61c4089801e022232ec00f1755196e0078d0084a3003c1284651801e340a323c00f17b118e60078ccc8c6f003c5e04213801e084a317c00f169518a60078c828273003c09c4625801e2e421d5c00f0755187e0078a528103003c040461b801e186a30ec00f0ca1186600787108c23003c30c460d801e18e2305c00f16ad0086007802080d3003c0344509934e08545494391891e0e4224ac0390a110dfe24a837e889b00e4226441999d21062302c3691179180e2498b3081b703ec06d428786ba0a1a300c1dd19790a0e28782828503143c14045d9893e33822eac12d1a61085e24882168b9b298c55d45ad85e634122bfc57b19e914e61b48cd48a23003c1b582010e21036e05e80da8a13028c48743c986fa0f22282ca6106022b3a26ec583165e092459b8c1489b7003c24084da8963142c5c24011809a00445ac4489932e29ac1be8a6688cf2dc429e8b1c850b143c142407380e6330a229c00f194511361a5833c887f00dc2bf81ca886f008c46a4435812a2442214c0950c2110961a68029014604242c44419822e0d8c1ef8531196a09b41d48324879b0b145fc414386ce050a1e4c09b194d0f0e1a683551609))) (q (ReplayFast.packedGroup 6 0x86c00e84ad0afa02a458889db00fa0ef44da814902aa06221dece050b3e1f1c1c6808680fb12b42be8983044a0bec349807d136a02bc676861505d612941008ca11a6d01f603e8e050b3e1f1c1bd8086815305640a683f9031202a41d3830305f60e8636085db05d50e1e0c383bd02260f5c17c82d989ce143c16c4303874e0fa210dc4ad003a0d9c60f41a78436089424340f38a3e0f641544073807a03cc0c08080803b00740ac8072824f284c27485b9146501ce00e8161003a053420383030a8614f403981270302254a093c01d080e057c03983a1077600f418185430a7a0f641b584ad11aa02e434e806903b6118461486e713d901ce20383030a8614f40398181070e01cc18185430a7a101c0c0812680e7101c00e815f007a0c0c2a1853d07b20dac25688d501721a74034846103fa30a40d384710ff621740394407803a053400e83030a8614f4256839902c2119c0af838d080d069e11d81a6880f1a940508467080e06442df85c10b5e1f1c23c887d13f511e63118a1d0b0e2642233c9b1146629b456384791495101e4f689991476119c5104303803a056420384ad0606123a238c103021227d2181c4ad0732101c23883bb003a057c0b0888f0206009444980a10962250c0f684af161a30242cb823b060631dc57d817d0ce512c65898381161d11c600e814d08e1123e1cc887888e3101c657801d08e2058444944798186318c2d887c7047631da238c8790ce60af438344678c462f0c65344379ada199a203c01d0ad211e20b9c17902e50f4e25083d286f7123c1bd43c383f6166a0a1c40702850e4e27b84da860300ec34042a986ce0aa213cc0651b1d081617e865c839f026c21b41cd8aa6199200ec01d0a82150c44284ad012e12b41b38c53003a15040e640a9877a061200ec0a902aa3554054815b01522fdc00e40cb8f620c9200ec0cb0152055400e853d0e221cc43b0830515b612bc56b40cb895a2164054c0a902a209e44c0801d0196081413c8caf14e602843f280a90a3e0dac0e789110b4606442e087c7136a293c3718ca684f3081423c4271807221c2102c51f04f202a4138820484f31594054853d195e147c6338551110d09c6271856c840b154444441cf968a0ee42878271130613ea054c1cf015200740b281791265073e05481cd93b62b2c3b189b483531434230854681530e4c0d480a902ea05e401d84ad09a211c408d853d0a6600742be89510ace12c41eb85290ce2076c2d18467121e081448f838f017e07340e783c304f2289c155c0fb0dd909e61c785931245081657c8ac505fe2b5a0d4c393095a1344238853d0a660074155803d01ea0ef41dc80f3010213ec2be89510ace12c41eb827904be19c40d4820485570e4c15584ad09a214f42e6838d12b212bc18045cd958a08ec2e682ff0dc9173643389d0855712b42be8567003a0e4c08d853d095a13440bb84710a66032c1eb8529096225440ca85a308ce0aac4ab885e855701041db866d116e13ec3ad82050556073e1db866d0f621d6c19d81cf0409168e18a8cab079513461b38cce8727059400ec14100390c064d98a3513b2285456d8afd0b4609fa00ec01d1aa9069e4e5830500fa26920b8c3930e01049e1808abc803b12b400e817102fe069c04bc0ad1b6d00760a081450a3e14cc0a48caf0a7a02e41ec83d70b9a11c40be86a5012e12b400e83b7062a1c442568951024e13443a441278e161a5c402401d82fa0b5c360895b001e01a427d8127003a0aac126857d040a2c7434d401d92a200724adc6c1079601a418881268b9b32bc0d3c53d0b99049e02881270252003c01084fb0352069c1024959933e289c4e289f9010e2f0c311495784761d4a2d1c5b50b4638124a9c39314b52546174857c92872b1c49fc381158524ce56e8acb05fe2bfa42fcac1138a0e0c56247318e62217a492c575170e12ca487c90f1491248e4d784af1365247e4fc84af1429244608480fd1455243e52084af149924060818a00907312b434a8709106a099464d88388e7b12b434a8709106a112467d838d0e79122e245849105a123861b388e091ef0dac1ef46df8dbe36ba475c14b03092386056839c91bf12345c48d7a8bd717ac53648d587f60e62460c10301fa278a2f1c5bf0bc60baa45ec11d07bd21661b38c52900b1254658880510b1178e16785e2887710ec566430186022ac23fdc7fb15491b9e3738998916f138c27b84f50c3d1c1e51c8a29095e28ca21dcaa508762b0a04bc707012d1f961fc888483571f9412f81ab046122ce02882f8912726844db84af1361223e4fd8a19095e284a442c88516212226285888785d21a12442cacb095e2c5a441c50b002302bc00882f88b2708ec2c947fb806e1fec4d08abf1562290c0f08608910302ac17c487f815e01e243ec9ed060a281222ec45d00d121e653a8a5a84df09bc5c54073947e27dc03989c28b5b16b41754871806a28c228ac0c50a2921b609683f88d2f00d434b4805892a21b4658470b8052008c38547a786c60c52066c11301991d9657c830115ad1d865208429138917362e687108e931d243b28a7703d22aba2e6c5cd0ec22b5a388c7a714d51aa610086a88e130e3440246a58e121c42156c2011a1d073615681f10d4a073403445d78bae2a5a436c35106962c0a433c07d13511cc608181090e61) (q (ReplayFast.packedGroup 6 0x436086810b11c9159647d891a8abb23bc08088b08a6700dc01a88b48a5324340f681e51bce321c48341df83ca077c47c433580a601341d141d980d20cd40ec40ff8a52239407f88b08a5303f408488b88a0f127c61e4345868a0d3c4b341bd97022c740de801f064913a61be821483c7078c21244db9a26019c6cb44d588ea1aea082c10502122402082ca5d020a27aa268c0991152236c634897889930bc434a43d981ea03bc166435986b20f6430a445d9a3a116c22e405d80be0172253c10713c1119e09e846687a715dc25383d28963127c34644af96422f9c39a41bb8956334a041c47b090a0bf40dd8c3105fa2e4c04141bb85fa06ec04144a58a1e089c2a4448f8222033a245c61d0a8912261798790837706ec5c944798a0213fc3e6447389de1522238c45f052e0fa426f44678cfe01d417d86310422020e1bb8375010600820c6c13d031a197a137c50104dd11860c482890309113e2828ade888313d427584f7027304e46a4443f89de151a203c4e509da151a1f4c1fb03790f66100854a87af11cc23d84ca870f14841c343d18ace12f42be43c788ea11f426543bd817e330c69c43b795da2ae21d0c0bf198624aa1c9c34907a102ae055855c870f143c61343839b8a141a1bcc48d09a90cee413812d02d204b41f68bf7193227341c28ae8864f126c26a42278596089a187c6770a89098e25b8262860707a422742b583da2eb2131c4bb016201e20dbc4b7036d085613182150e29099617887e6836f12ec243414f86ce04c2079c09906a20d144b5407d8a4e2d8a00ec51f00fa13d436080f300fa00741fa8678803b0074079807d029e0ecc40c8099083a21441908808829f05840a680f30ad205640af807d08ee11bc27183d90a3e0f5c0a781b7024e2efc15a41b789ea13dc27884e3031201cc30f40f380fa026420e80f302ef1b3c37d83210d7903ce03e83030cf2026401483d7064e13d4278841d09c6147c00780f30a7a150446d897f12720d440f781b70b3a0c3c4b482e3072600e43ad8b4500e605dc0c08dbb11522dbc478826512421e1a0dbc0990052010c4628035036d0c3e20f830f067503ce03e83030cf203ca181c07d08fe0c0c1fc42b5824e1a0c26641b781fe030c58f40f38a3e01f427a86c109c60f641eb83f9036e049c0798891070a25c20dbc07d036e11dc23783d90992150c6e78c4a80fb0ad42b8807c856b01f4668851f044a0ad219dccdf0f96208c17886d50e8d0c3e3ed82f110862f8c3218b23172e20fa112c2fb04490be611f824100d10ad61d382eb0bb60c0a03ec07d102509be281877480fb01f4173807d1a16210c28087ff0f5a14641798499175106a622f88c880fb06a42b881b703520f5c28f85770a160ba403e87db05e21df441e87530d5a1ffa0d4c26f0352204a137c1a9036e210c3ed850108ae1eb42f485170ac220fa113c2c900d10896668866881a303d406841b7803a06dc10dc2cf0dfa21020dbc01d036e15c40a741b7908206a61d3851f025a0e84593414f803a2102068c2fd01a102ae12582490ecd021e3e1872d0fba00ac3b4407d81f2143424f807d192a06a203fc4970d3101f614b850d086209bc5da401d80fa01fc2a083d7003a12b40438d1516320ba4173821b013236fc23b8481083e108419d80ab015e2fdc0ad8719046e0bb40a78973122624d448188f3114a248421381b6829f107420f88350e7a24ea055c07d0842107c1eb833b010e01fc2a0801d095a345417482e70436026418f8dbf083a08e40558151028a2d1468c82b10176378c11287091072053a112c60f013200a446b8965122621cc48188f300de0c3c0d0843e815701f41eb808700fe15a42a0801d05d20b9c6df80ab09d613d4360800e815712b468a8b1909d611dc27a841d084205940598719015205d4112407f803a01f410d8dbf00fd021e00e807d1b7e086c256857d00ff25d404c831f083a107c25683d70c763774384407d80fa007404380ab0ace1544113857107ae14f4110844112ee01fc111851f0a160ba41738b7d06f20ea43d84087895a007403e80ab0a822c6429e85510a3e22241eb82e905ce021c059814119ba1c645c082258882122c0c782391672089417682b50d2620d438485f9193633ec39342b5856a12d2112c383091612d431686351646161418482f1019734243c94087803a01f4055853d0a16147c1eb82e905ce154404383bb076e2f6c10f822505fa1ec40544087803a01f42a8851f111202ac2b4856705f204a42b8808703160f2c0d383a906f1021e00e807d015614f45ca821b05ce0ba42a8851f111215a42b3854105f2052428583d7077203d40be885b01962e0404383838d2620d4178873d0bad021e04387650911021e4d789d5010e300c70242f98aa206240b2822510fd099624a8109020626e41c189fc815712b400e807d0a3e142c1eb8b190156049e01d8880815712b400e807d07ae147c28583871632220c2a8888905d20b9c10d82f9029a02ac5b886d9024e1e2437185eb0e121a4c132873a870f2c6405988b31b0d0be62b882e905ce15440c48b4302ca2ce41dc856b09f61ec40d3869f06f102ae1dd86de8153110c1e3407d84360074256807d007602ac111857d01522c4457f82f10d2a04ac5ce8b191a1e139c277806705f102a6256857d003a05640a6838680fb) (ReplayFast.packedGroup 6 0x57c09f857718a2180416480e30102343c0ef4045800a011427b846f09c615bc27584f501ad01160af80028013002402688f080130d340018917000a0264014841d0012011429f804d12f224144bf810b03d2109c37c8cb0809b05740014045800605744c04003808a23c4026804503ba000c2d18005009e05b402285a30006077402680090a7e026401484eb09ea13c420e841f0846138c2d28047024a22fc039814b03f61d546438ceb04c2310448680de8297001400181dd008a01342d1804f0b4a011c09280730a7e172a027c04f07660cd4007404f9bd60024027853f05d60264014841f084609841618c410c52183c0238533024a01cc06fc5890b4e02644bc88a901be2312026c981008b0774001814b008a14fc02685690aee04bc6ef81df923a026420e886b11fe17ec4a5404d800a000c0ee842308420fe4026862e808b01140eec1dd02ce07744c0800303ee077c47841f789d6138c262835902c9077e0ee89810a7e108c1e1800901320c7c20e89791152236c494897f069e0ed405f85291b761b4c6c541dd800a04fc00183f51992209a0dfc4c5073104fe00284eb09ea13dc27180d79a920fe2026c053009a0e6a03bc5930131002e2dc8098800700141a680030016167c04c841d02ee01dc05d82ef12f1002e26880038016035c0a5800281af0534005404b890213dc171828905c1002e2cd800b0a7e035c1a685a3013200a46df81610b3a012c2eb85cd0c1e2eba097c099063e11bc21181fb17a9035e2cd800b1baa00142b4857c80a3002447680a511c5002e2c3859a800b13dc002800b01ae1784302806303fa014421981450501014606b85e1000a181402884e309d615242008579001613dc2e9812f027e1694175816c827f035c2f080050c0a138c2758549080207dc0ed8043008e14cc0928073027d035e00584770902035c0be82a5060208da06bc00501ae002a09fc5a303b9035e023800d001d013e16b804e808b05344a6400d8132107435c86c706421b82005c005001a001402284010016035c0b48275168a011c092853f01e622fc0f080430af20bac09f81db03b904fe24084f705c2011429f80050802002c06b816904ea2d14023812501e622fc48b8db3053e183c2f540d7808a0014200800b0143056c4a44045800a002c08a84eb083a107c2718545104a080c5b683970c8e0a3c6af400b800a002c006c5e106d212fc302805f0739002e00284eb08ee120420e841f09c6003416582c9001605942008545104a0cac5b68bd70c8d002e20f8423001a0b0c62082c90596001427584770902138c005857b06b215aa005c0b1104a002a006c5a30132001401484eb083a11bc20f842309c6313c022816507ee10042a288250656080c5b68397046a0a3c45f804308c200ec0068c4103be34f44bd4045808a15e42bd80050802059c00280b1073a02846f64045800a02c427a84eb09ee138c2a2882504060a3c06b8045030901ce1a28098800b001427184eb00e615242bd85e118b2003a002c0730bc2001427b841d084604fc0df8280827f1794002860100e617842f284e309d615242bd8dc7189232ec0724073882e01cc0a3840e80e7001420b89170bf2107c21184150a7e18041618c4100e607842ae4073827e14540398d7e8abb183c02185330ab918065a281e101320c7c4738dd310d634ec46945f9882e057420745eb808607840ee45e780ba2d6220bc005082e000e1a68099128e251443580031141105e2d1834d083e108c20b85e50b4a010c2f38c87188223a4299814b03b9179e2f285a5082e00141a6814b0b950bbe17788a88b97010c04c831f1296228447f88bb141207a42e545e5800a166a2dcc8ef113231a446544178a7e105c0a5853f0132376c4bd459b8132251c4508c6911a5077e04c81df0b27249c467889c8acb0a7c2f241e58aca23ec0f288fc8abb0d3404c80290b710016002815f081d0786451855c83bb02640148cb111e10436086886f11dd00162c9857b000a178462c800f0b36012c00285e11b7a0d342ce85930b4615e42f38df30b9a00dc0ee834d013200a4658404b869a026447788ed0096226201cc039006622320eec1e103ba23f22f3c4f70bc236f414282eb17d605922dccd3d0b7223ba2cdc161081d0d3604c834d069e25ba2b5cbf704610016002840e809f0b8c0978051009e0b3216bc4eb09ee04bc16b85e681430bac2408d0c800b026418f85930a7e31bc2d18579005205340b080a11b7e16742eb860f0b9a00dc002859b11de15ac40640058bae026418f853f18de16746df85a3051600122ebc4eb09e200fc11082a5116d001604c831f18de183c00285cc8b47229c63d459d8132002435388ef11da012e0018860800b00dc04c80290b12012c3e385910392180400289031952218a050c16101320c7c6378029083e108c05085a3188224342e680370b3623bc44c856b0b39166e20f84231882173401b80990052166a2e6c09910ca24544898003113516e604c80290b1234f43e3896f11b20f2443a45a385862fac175459f813225e44b888a9000621da2cec1071019166e4538cb08b27105c0af84170b0f05842b6c09912f60d3c04c897b12ea22b4001887a8ad7026418f8c5a81c3026418f897b18ba25d449688ad020e02940ef80e08acf0d0c04c831f12f6317445686c3118d))))) (q (q (q (ReplayFast.packedGroup 6 0x461d40cf8002098a064c001034d031e00080ce80f3000403c40bb80021a1205bc001053902a600082f481430004694409d800209e204cc0010c61022600080d281030004135407d80020a8a03bc00104d901ce0008be480ab000406440538002121a028c00109f5013e28f84a4809b342438d404b85720c2a023c47508fa131a00cc019003e0dd43064045886e3522021c55f0fc100fe2738472807308cc17e81aa805303d403e401d892e04da009c10b00a9003e0138302801b126c36a400b8fde2fcc3f84009816e0d9c31b400380de0ef2000c001001a2522000c00b000a000c029800900010036000800b00060ffc02984eb09ea1b0435f400b80060abc00640038026000400580b509d6138c201801d0236000c15484c51b6d000e007800102a6000c21184f716ba10740ab81c3003a00a429e81de8053000c4a6400f8006003c00ec0010016100c2718cc90882209a005c00b0027000c4a4400b8006000400584eb08ee13d4240842109c60ffc0a98157002614440b98441003a00bc6c3806703e6307411b81750151007600083ff07f1004e000815702a613dc20e8423001e2d740e180128017000c4a4800b0bc2138c27585491bea000c27b800b0002054c5ae81570bc2317c009c4f716ba026418f891d114223fc4358dd3042a24c2005c0031292000400184e30016101400981ff08820fe40178d86802700040058157000614fc09781de801700040a981570ad9000e0018005000213ac271800b0026151c20581590cf2209a009c0030a82004c4c0400b80060014000836b0013065c35f40038002026418f84eb09c6000c004854b12da37ac206815502b20e644bf8dbb098a10746e682d08013000400180b509d6138c1b486d70a9212fc20683a2800700040a88003001200040ac8099063e36fc20e815512f225fc4b88877115236ec1be83b50fdd002600184e309d600242a480010982080405980130072002c2be400980060004271853f016613ac08c830f0402361a001c00102a2000c00084eb09c6152c2378477099637ac0ac8009013205044bc892912e2319c46d88a910ee373404e85290cea0ed4389400b832e0002001c00102a2002c00184f71b7a0a12009c1590001002e001800118be05640a88009013224a449c890512e221dc27488a8801305540004003869a000420f84230cfa14fc09d88bf0006098413a8be104e631040704003840614fc000867d08de05040a881591b1a0bac02585668003002c00e84f7000637bc001800b003a0004004853d0052004c642803f007a13dc20e8dbf050a190433d868901e2252a014c0031292011400e8003028e057401482830102002c001801d0446011a014c04500022d14005800902ba051c0a1800b003a0ac46f1853317fe0004004853d0c1e03fc021800311ce0264014831f18de13842cb8099128a21ac1e488d2808b0004004800b0286002c0018089003a002c6df80030c8213dc1428045009a00bc3c48944809b01141fc84f709c613d42758138808f250447340458002002400e800b00060ff40448dbf09ee0a0468c8015018e34840b4401d8002000c007c5411299002e0008009000615046454009929a000e00e841f084200040028d93001e00246df800302b6002c2a0853d028603cc0a2809911e225c449c872510ee236c084837d039d00e61d98242803b003c0058001028614f42a08003083e10840028d93001236fc04c8029063e23c44b881050e4a1252007c0030002002c2a08c5480172604001c15f000500161ea801c8007000400183fb003a05840a6836707f600e41fd814e8007000c27584e3000a151c00083fd0ad211fc27a814d07e20fe2002c0010a7a002c0a68004801711dc20e846f083e36fc0fe84cd1b71001600180010a7a001420f8421001600746c98009001d00e627584f107be36b408988b6801f026447a8975121222b446e893d03ce0c8c64b400b800a000429e836b09d6138c1ee812712ea0e1444a40058006000429e8c4a80070534000800307f60d9c00e88bc800700042a18deb0a82107c2108003003a364c45f8161000a175c3078099005223d44ba88ad11ba21ec0818608800b22fc00085430a8211dc23784c701320c7c20e80510b761ef404c831f18de10743ae880910a223346eb8321084e06cc2c788aa800700042a1854108ee11bc263811d09d611fc27a841f0842138c1ea83db1b260fc441585bb024e1b7a000c001000a026420e8177001d000600280030bc2000420f841d00150006000894900720004001810d009d00e6000815b09a1002e25f8382801300e4110888a800300240008003191500060af80010006322c004c0030bc2138c2758df50a91000600184e309d615242b48001097e000c27184eb0a9200142be400189c613ac00185490bc205846de8df500060794001800b00ee01441a68099063e2344182889f126e21a41da80008007000c00481451292000c0a38009808a01340b480450012000c48b811504ea2d1407280470176049445f80a10a7e01cc0f0804312f224144bf88c5067a16d467740a1808a2602026c0450142000a022c0030012057c0ae8917008a14fc5a481de8013000c00481451292000c0a3800980060024026816904ea2d140f0804f813223c44b888db0a4621da026c0450a7e00240018917000a) (ReplayFast.packedGroup 6 0x7ec5428aa50342009c0c48a5b13422af403689c702f6290c045810b02062b244fd80c50352165c2e781c903960a2c623843a8353268463b8509034f057c565408b83b6017c03380630c16080c0fd8a85154a0684013818914b6026c5668c11006e173c2708c090392072c1ab8ac3051610e41438ac880db026c5528037159a01b404585a10b9e07240e5828b052610e421d8a29050e2b24085863e83132ae40ac8aca82e70ee403b4049959601240cb8a5a809f07bc212404987ee0124514804f02f6290c0b989fb020602fc0c481611342026c0378c43032209842f14189809228a4027817783020eda0b9c0491452013c0c0814b82be0eda027c18f009228a401e89c702e6052c0af8385158e0fec0c4804f054225f20a5c9c702e6063c21a814b070a2b1a0a5c049145200f41fd804f1a560e2407a814a82e70124514814d02fa0eda024c197159605cc56383fb1592296c07e817713f602f436285af0b7e0644024859882ef051c0ae80ff148505ce0b9819714b6028c5658ca5028e290a0b9c19714b6028c07e816d93f605a605e85b282b732ac55f414f99562b0a0a5cb7b1585050e0518095158e1a0c4e3413f84562a92078c49f052e14342bd80f9035203c42f78b8a82730f5428f857b027213cc272828d09be065c09f84cf072a0e5c30d813a827f0f542bd813909e6143c26f81ff07b215ec09c84f309ca0f5428f83c4827304e4231846508aa0f542bd8199082a153c323413987aa04e2019cdf11882152a011c0330136008c658413b809e104209cc03d0ddd04de09c81370f96083417d8d111a1a1d1c411879f04de015a09cc1371a461f2a09bc1370f3e34243298b2f12161d1a09bc13f088e04ec4108137103a112409c4137827604fc22381370eea1a442be882119be2e040d78747041208ec26c8620827f04ec410813f04761d1a09fc13b1042337c259862d09b21d1a05cc37b017104ee09d83270e8d04ee09b877504b6208a09cc5f7103d04de3a3813710420dec3f64137826e04e42508d8d07ea204a09cc82319be3054321839f167a1d1a09bc26119be04e409b82f1104609bc234855919c504e62be8137901e15c440941278a3e0282090c4510bea07c465f404d8476013439481210e2a0074093871b08d21d042b88738824f08ec00e86630e7604961ea81970249048600e80d104760134394871b003a147c178866305a6048439c83a70bb62c9a026cd7704761d046918715182e190c5918d0b0099047e5cf8796820b02e439a40e18af2144a05cc4910412086411d82d5042e0c1c25a830903ce0d5408481ce803b02e43fe87f70af2007405c8d770ff901661738058803b02e43fe87f7020a1f0400e852101c1007612480b90ffa0bc428587f707ee2dc400e8736820b144c3b640f18a4215ec21884590f4e225a05cc0f101721f02078c12b01e214641798d230eda140c6ab8736803b00743fc40f197da1e62070c7991af21cda05cc3270e6d02ae1f98bf702d1021e1268be10d22177c47b400f81fa003a042c50304ce2cd2021c085021a010c1f98beb07aa04144154043810a043402180ab00ea350a021c3f3010a04340218087023e049a043c3d50f45010e1ea80430f51021604283db010e0f7417c4087810a021c1fd857b09aa34342bd808507f60f7404384cf0cee150c6ca8557017203844be40b98a42155c4be815f05d60584126828501722a640c082b281c3057c2d640ab82560bec0c34087810a0f741ed82f9010a0f741ea83fb0af603e426785370a5a19dc0638d2d011a23aa042c57b009e10541cb83950c36137c33b857b082a137c261803f072a0e5c290897d02be03b4070404f809e0fdc04283f31035021602783f307ee1ed4027810d07e60fdc40180850256021c5e28784810f200c04282bb048e1d6409d86b1109102162bd82f30fc602143c2850f0ba2213420d80870bda242c3ac40878c261d62042c57b105a1a1c424842b0eb1013e09f810d0af60fcc0938085010e10541cb8395009e050c3e8408785e21222042c3f3024e140409b810d0af602ac2ad864b0c0e10541c58397072a04e404382f1010a03c439c41438286143c2e886ab0bd1050e28080ab010a1d3209fc10d025615ec1fb8bc5173a00fc02e813e827715ec218813b06c20e5c09c413f82560bec16e8b9d030e0b64277864f061d04ee258845f1b2a11f466b84df1b3a017409cc431052e117c19284df003e089c1f441378936126439c410d87e60fdc0868137109e0fcc1fb88030fc60dec3ac4137821a0fcc1fb813717d61ed209bc84f02562f143ac8cfd0f0904361f9810d1002206424c8501026e1f842af82f10f66156442585f716360d7c1b8882a826f0fcc40c88010ac6190c5918d0917d61eca086c3f3021a04dc08281258c5613e429380f505fa35fc0924105820a35ec3218b230c9617fc24687d105fa0bc45cb83b11ad620a209bcbeb021904be6848790824f1e742af87c8821b0fcc0868501024e36443cd41278ac6192c32185ff164634243ef8720821b1e7468486530b060432092c3ab03a60ada08fc5011b2104365908744820b134c28085e90f9103fe15e89a081e7117c14b8471112e137c0dc85211bda06f2078c37f05a1038e28f850f0a9209a405040e18566047c34e40018002123a06fc001070d035e00081b681a7)) (q (ReplayFast.packedGroup 6 0x273a0efca0b03bb054c57940ff83f203fa0ecc6e90b7d07061b38c0c803f070400f8c0a839f028c0c8413d8e0a090a091c13d0245073625581d71636369411b8337011e056a0e5c51f1b8101ee1ea807a839314942fb8b1b1b4a0c6419c40c3818616620dcc1ff0511047e1d78020820b00142a240e38aee0ecc01780e302be29ba03fc20904920c8412e842d0a5e185c17f8d6680ab03f40b1403d80aa02240b1402780aa0392005c027020a1fd4005862d007a2c8c3df8d09023d009e08287f5001607243cb80270e6a33f403f876a804f06e432c85850ca62cbc32b858d00161ad401341c9837219642c28653165e195c2c6800b0d6a342c013c7bf004e1cd20dccd090f2e06e468587be837300f40054105801606e43df81050ed6305c3218b231a12342c3cb4105837204120d8c12d0c65002e00e87f30016030412d87f50a1e049c12781b90f7d01fe1728b0080171dac03f87f10fe6145c0d88d0b001506c63cb82f30392002e3df81b100161fbc19887348393083417d8d110e6a36a43fa407f80fe1fca082cd230f7d01fe2b083d30fea00b43cb82f30a3232ac21887ef092613fc5d4403d801600f439a400b85e21ad40e587f10a2e002c3f985750cae194c32c858d0bfe2cbc2c2810480171cd40e581b100161fd42bb87ef0392111c178820900fe0e943cb407f8a421a4403f876a80170bc400541cb83961fbc22381cd0fea180c2fb8796839b147422382f1095617dc2218797038e092c6d1865517a60a5415c863d0af204da0e5c51d088e14340e587f509462d020e5c1b10fe60de439a41c98a1613f40d882f10fea002c22b85610f2d06c628681b10fe214742ec41b185e22e5c0d887f503730c9c39a41b18ca62cbc12d876b167a1cd20d7c55f0e39030606081af1035030602d87c905e206c417487730e8a30945dc8659172e205c1e980c083631d1402d87c9036203060608818836306bc017881a835f016c0e487c881830dec3f5408589aa06e46da405b85ba083468682e705c61dcc3a2879d048e0aec40d85030d962ccc04286490c9a17742c28bfb00b606bc0d88815052e2ec440c8817047630d428d88df061a112c060838f1b15072619387448387100420283fd00f5014602a8d4e807700ec028407b807601ea09dc03b0275049601d8124821b00ec08640438076010a022c03b0089006601d8018801300ec00441b980761b5a0dbc03b03b106ce01d845c835700ec24541a980762d820d3c03b05f1066601d8198834300ec28841898076114a0bec03b0ced05de01d85da82e700ec338417180760d920b6c03b0cd5056e01d8256829f00ec0e6414d807608120a5c03b0cb5051601d8250828700ec32841418076191a09fc03b0c6d04c601d8212824700ec312411780760eaa085c03b0c3503fe01d861881fb00ec30840e980761832010c03b004101a601d806881c70ecc0ac802e81730bc457f404187660534017403d89b218b45c7403b8172010401e803b085e1b6a01dc03b007a065c6c140b98dba3344375408b897a014a028c50f0c72014203dc10d081d012600280e2804f0bc405c8b8e8047031407b8cdb02e5004e0248027138e004c563844500462b240c48a5b0216268404d806d1585004e0118ac906a6062452d810b1342026c009402380f628a401389c70046022c5638683022e04744fd8ab101fa09fc0748abd052204fa07ec18914b616bc2df8ab901fa026c0a089a081fb01ec514818919e2296a045c18914b601ec51480fd014605b401389c70312296c0458a4302fe048a045c1170312296c03d8a2901fe009c4e38023014e19b449f407b804e271c0c4818100f627ec565814b14b501ee0c48a5b0092036403d80a301362b1c4d0808b026234ac09b41318312296c0118113028501ee03d818914b6040c0c8407b8312296c08180d9004e271c0bd8a430b82170c2d38bcf00f604c45648d2b0726053a098c027138e05ec0c48a5b0f8e008c02481130d062b1c098800507be0d8c386814182c22b2a098c18914b6009c0bb89c6804f009c521823d1571048e0a283b6804f062452d802713f6040c214406d8692004a013c1a71571008e01380231486050455c40278046290c01382b9047a25f202fc0051839008e011802700be019c024818914b6042409189a100da11145638d3b06fa056a036c049138e0e140364123804e062452d817d1595008e0b88ac3004e0ae40ed805f00ce063c0d089a10046271c0988ac7068e32cc0918a288263019c02f81db004e2b0c0d089a10046271c024813080470424024806d068e008a0bec18f02f90686565818f004e05f615c816112f905c60c48a5a824706040b84027804e042e56581611571022e02486d080db0e6c56340279562080c566802706a20d2c55f8ac30622019c192402783b62ac402f806700c6182c552803703f62a14013818914b6268404d806d01160bb45d685890b5616f43e38acb0216290c0be814714520aac4fd410b934201bc63b850902be27ec05f892b0b92048a045ca5b01fa042c0818a29159227ec1508181018a311c4e38389158501b655e818914b6268404d81fb150a009c02f806700c6182c55281a1006e080c56681db009224bc0368a2901fa0a4c0e4858b0b2216042db835706a203a45648abf083227ea036c1db00be019c031860b0406) (q (ReplayFast.packedGroup 6 0xe66f6857b0aa614ac2a08039097a03f4064821f037210f44bb8c3306760f945a14039805a005c03284a900ba013c29f83d70d1e2d640e2807309f200e40bf83f080e715ec2a9852b0a6a034c05081ad03ea31145b9811906760f8c0b1402d80ca12a46f6855304be034c1d6807f0042014c25e808f16be08c40168c4080cb01cc105806480e7013c29f83c716ca04446f680fd0aa614ac29a8089090a11d4064821d030501962a9825f01a60eb4077404f8af60194027805d0735013e03284c50a6a042c056804f024e0a6c14c822c809f019408580b5015a02c416384b7098a15ec2a985350676019c03e804f0459019e1d783e3174101961b08431038a154c067806500e6019c16680d91a820d6c1b0852b0a8230cc0328067059a01cc06c80950aa612ec25b805301c2026c1f840e3805e20ca070c55302660f8c0ad80d281b3154c032837506ee056c06983af07ce0f8406c4073805e019403382cd0aa614d4175818d026a09540398131053e035c0d6807e813715ec107820b00420ebc41340978d1e031203fc31b075e03aa02cc7230e3e36043904041813600be017810700b21d4a017c02f00b204da017cd77025215dc08384a11ae20ecc0798097005e057c02083d300fe1dbc3b487810ef21dfc24e832104120014178862701c6291c5088373074101fe285805901c2039c03f83310fee111c28f810481cf041c073884481c3142c08385510f861f443ee83210a3e06d40708a9a825335dc08380590ffe1f6c1bd8840822f0bf45cc81d3022e04a40478b38828f04345cb406f80de0e82083c3f50ae20ecc0a380590e9e01640838830828f01642b882df0fa5044e1f08176818f044c063411582463582087c6530b061022070c0e10eb503ce02c802f0aee117c21880f3000a30741b181bc809b0134009409f8272027a070c1c51856101a02cc0590af2144c070819b174615e41f58579013e007406082f10e9a0dec423878300fe33ec40040e1974603840cd810f0af20faa087c5790ed21f743f083f70a160cbc396846d08ea17f467e823b0faa1e440098b750bee075c17e8b190d5208da04bcd65065a335c04b410d8476195c32c85ff0b0a2e0c6978b8e820f0dec00e40e785e2039a081c57b082903fe00d8015011203a2077c20f004103b60b883ec804b01a4166834304c20092030c45b00ca018425581bb03660ccc0ea802081d70ddc01040df8f4a1ebc6c087b6813f0f5404f4025806a009454740918122369458d820b041e096433040dd8af602dc26f40db838615f206cc0e502d5035608a8432818b0d041b640bd96ce0bdc5b240b78af6065c20a8397072a042c09d40a783360ffc021813907e620b204fc19703c9026e1758006812f30a46a884ce812b0eb418e409389ce10fa048c2fd039901ee09c807a80ef09340e4406d97c612ba027c2a70ac900fe01f84e709de06842a340238a3e00142a4400780da2bc40278ae50692008c5058007145e02f42cc404f80da008c0f38007009e28ba036c07714c201b40038a2f0046282c07d816880ef065c00f404f80463014505401f80ee001c51780231416007c1ae836b15ca2bcc3118af515d6001c5178023141603ec01285b10b6a169c04881e3089a013c5548a93159e068c06d826107d10246051809f03be298200fc07715d6001c5178023141602f407d809101d616d4049801f17e1024e0038a2f0046282c07d8025006a03f42a1801315ea02941aa82b4803f09840038a2f0046282c07d8025006a2b3c45780ff002602940f58bad19720d54571801f15e90246530807715d6001c5178023141603ec0ec81ce80ef008c1b380770122063c5b78162812309ec530407780ee21b45794077998a00bc46a402383ba29845798007145e051c522815d057a269a003c023000e01dc04a809307760fec5728389139e05ec04840938126298404a806d004601dc0038af1027610440868527072a30b45718d59069e1b3204ac077000e024c575841507020eec5724077800e024c03b817b139e0e141c48aeb15ca0d6c19f809507f62bca04ac13b0822043407681d1028101de003809314c2008c5058a45017e01dc0368b6901220fec6ac816316f62fdc0f88ae48123024c0b340778126001c4a78aeb082a0e041c28ae5139e30645d2818106322b7c05b8504800f008c505809314c201dc0488a4502c602fc04a8aeb01460e041c28b6915ca273c5bd80a71ab230740034095941601b43688b6f16d20d9c6ac409180ee04b4413407781ea03bc0498a610046282c0818025026e01dc1dd81ef15ca273c1c08aeb00da02b434180970322076c0be85c5084a2bd203bc51f1ab201dc1948b2d15222eea03bcae507820e041d48c9115d501b604d809503c2269a011c10f018a024c530894f168a143c0118af117c2145428f85490a8a01dc1df8ae5070201b457580910311008e5a2810f0126253c06a8ae507020e2457589cf03021a0c22782bf004503561dd8c19174a0c6406f409382de291406c8175139e07740f489a70126282c05f80d515e2282c08385a9179e03746ac839319562b9206cc19701b20eec572817503e30e244e741df82ae269a05bc53b016d03660b7817503be07a406c819502d6209c00c866f18321b7a0f7c389174a2b920f4c15715e5079e6558d5883cb043420841e197ee) (ReplayFast.packedGroup 6 0xe9417e80ee81d7082424883f3025a0fb41b784d681d30034073c0451b0200f2055c197025a02ac0c2400d85da0034073810f186d039e17e8058804335e404b4005800a008205fc0bf00410206040802081bf12b426d402f895a00ba05bc0b700410376081802081b7037401040a7814e008206bc4ad0221011e023802081a712b409e40c58272008205ac4ad1b09020e25680828167069c0104099895a238204ac4ad0559023e0be80208117050401040858ac2008203cc431004101a607c802080cf12b408040658af60082030c463004101762568b1880b70e5c0104053899e0082028c10d186d0016685800480570dd404a4025832e01ea010c021004a2042010c025018200ac6c08101000e089401280210f9e11a40248776805700ac01280c08057009401587a080670bf40458d5b008100ae012874b0042356c19387ce804b009401580210a0200cc02883f3025a35a46ad80210fae0bc42ac8af7106d01460108757064e342c3f040338e7e0082015c02b07e635a40108be30c862c8c68487a88057008428087b30eae015c0104029815e0592012c21b0fce0084132855f17c61ee43218b23172e214c66385f710a2111c2418808802f065c17e8016804301940738d8100cd005e126802901ea149c5cc811703ea0b040c583cb078a02343364005822a005c2bd8827002e15ec17d812b173a13e427784e704220b74254820d00ea155400283c1004a023c0108661062e00cc02983d1174d009616e800502562e742aa820d05f6084408a8017004a139c27784a9177a08dc120823f097a13040db80790a96064c0304017822a016c02a82fb005604ac5ce84ef0aaa348c27382dd042201a402e800500462cec028801680b700ac09c805c805704ac17d8211010a140c6918b9d00d200ac168805701bd00ae17d8085022a0834015805b174e071c379870f08d5016e11c8c9a805701643cd802b00b50216691812b173a0bec1088069022a1d9c38b877f09fe015a034c4ef09ce0bec254820d0a0e048424f8b5b08ce0264189823680bb03ac095820d173a2f1417d824500ba0aec0758d0905e6195432c8bd30b0a0a5418381c704722e9a00fc197003e02d46db8541003e0d9c05a811b0c16002404280c4803f15040348005003d01a6059854100d2046c60e80d3003e056457f84c91621034e5ee8d0b059902ce00e85430a82133c059813f06c6007c0aa81590dc501a62a0801f000a2d342a0801f000a05e408d8c1d00d219b41b386de818b2e9c0bc85c681870fcc2f840bf8af62b74009830514e606740cf817d0afd029609a8644814303b42b9408b8152021a040c50d01f210c414b845f112e0d8c2a380f1062a0202030c2db00a2059201dc7c3003a36043e240278a02002a012c57b00a900662568101000d005e58a8a4f142e02fc5848d63069e0f3a00ac187002e0612001c5350a5600541618553025a05140508001000600645fb81848033005429a852b0586154c09681450142000400c8003030e0614012816304ee005a012c0030a6a14ac00a82c30aa604b40a280a1000206140c3801904e6005e114822b011e06b42a9811f0075000e00b8003090a0054096815902a605145a981a5041e03a200bc003090a11f423a812d029d000e0018d41002a14ac001814b05960b24610847b06de14d40508017081a02d41cd8d9d0a72009400e87d30e9e36ac417402585e21f4a00bc0170a7e0f5c0cb8100802f0054295800319fe154c0a58017007605c429a82cb05923084050801b0a8214fc07e802500c20312012c40d037d000e00a852b02261014012852b002a044c013800319ed009e2a9802f0972022a012c55301ae0e62001c53f0a6a14ac00a81590aa6054c16183a700020f8c2a082c905960b0c1308173032a055c1a1802701a6000c0618aef140e2b9c0f680a50049000e4f08a1b0006263a061c0c317e22792069cab5147a030c5124015802a034c09684f91739034e00a85530246034a017c02f01b5044601781ca821700bc3454107805e2462082c02f10590406017857c81ff00bc37a40fb805e1bc2079c02f0f2903be01787b481d700bc3d540e7805e215a070c02f108503660178702819f00bc37f40c9805e1f62058c02f0d6502b601786ae813700bc3f14097805e1eea044c02f0f1501fe017885480fb00bc3f44073805e202a033c02f10750196017884e80bb00bc3bd4055805e0fe2027c02f100501160178758807b00bc3a84039805e1d7a016c02f0e65005601782eb005e14d4295855300a2005406d857d025a065c0b34015802a0dd41d68cf6804f009c51680fb140d009e08084a6802b00542a08b47005a12f425c82c70af6154c29585350072056c0698027007a014c1f383e1067602cc5ac816a807b005401680390aa6056c06983af0416008201cc4bd0972154c1bb820f00a500b601680150a8204b4027853f058a05cc5a380190952158404b402d802a15045a3812d0a6a15ec16282c70a560cec022846117ee019a00ac015026a05b400ac04f0aa614ac29a853f005a005401c83d701fd00e62a98ded01fa00f200ac0150bcd00b602e802d002e2d6401c802d095201946f6857b0aa615040398b65097a03f402a811100a60f941f3833b1afa1532039c4a9009e1a3c611822f038a07d435b807280ab37b402e81a900a9)))) (q (q (ReplayFast.packedGroup 5 0x20fc092882880331404060800d804e000c0338019007e006c006804900250036096804b001a000c014827502a20134461805f0402137a026cd69000604b40468183010e1452014c0d3032a00a2025c4ef09f205dc1f7404984761bda00dc03f0006019c00d403f8006019c013801904c204b40ac816102be00ec6578a4b14da26c40378a1280770e34005401b8006006a013c003004e019c0204027800604b4033801900460bec052815902c2057c005806d195e1bdc32589b114da284c52585ff0722306a00ec00d17b9006e6578b1080170074002801d1a16009c005800305e61e6a005c03b003a009c033812b05da2e7400d8bdd001614046bd864b0bfe123411c805d16ca12cc2238092804f009c005403b80ce0132013c01b0a02007408a801d003633cc685879a803b0074001803b00360c9c39c401d80760bc400e803b0036009c4038b970ca6137401f8770804f0244013403f804e02a43ff40278076006c01f8059004e115a01fc01b064e00ea00dc0730006013a00ac50f0aa60b0c00082730029000e0cb8d810286082c00d83f30006154c0968573030e061427284f909da08ac0d6803f0096039405d840f00921042025c27d015500fe09680c28007154c0a183f3025a15cc27284f909da00fc025840f0006031a025c1430036000c07b8049816a0192001c0030ba900fe209841106ce031c17e814d03a60f3201ecd2102c900de0ce808f01b500d60068040806304b402a402f806e00d451140238082342c11d801300ba2d9402082fb00ea0b740958b9d09ce01740118093007e03dc04a8182805b065c04c802d008200340178501006235ec3218b23025d00c602180b8805b0264016803d1af203ba016c02d015a02c4079810700a100be017803100921caa017c02f0181012635186a11a0e01443c6403186f206bc00b8742805f0fcc2b9812d07da0ebc041400d8096003417682fb05fa00bc033807b0a1e001c02485010f1a1cac01880228093001c67980490f2101ee17d802f05fa012c00682ed01be140409b402f85fa0bec025800d05da01ec064802f01ae04b4050847901bf33cc3c740d7801a0bec025807b0fa10326006804b00f60bf40648099832e0fcc0a1812d0276104c00d80b5013203aa064c00d05f6012c39680c90476037c00940c9832e010c209407b804a360417d872d19961404060402587160092025c00d05da143c17d82fd005a03cc248823b0a3230dc49286570cb2111c2ff858517060e2c06480e900ce01ec06b818f009503a617d809f00f9032600682fb0191003600680e905fa0086010803881d703dc0c240e981d2003417680eb0412) (q (ReplayFast.packedGroup 4 0x2c245398a9f146e09c4051800e802707fc01e806b104e00cc166800104c229cc5278a1711820ef2004c023001a01a429d8531023a007c2a18367038200241ef801301160b1416481f503f62c5c5848a73000202ec012401d801a047400f8543004600741b381c100120f7c009808b058a0b240fa81fb162e2c2453980cd01aa009601789f306a223046a5401d8046003400e80a70061008e298800d023a0d8c1ef80811a89007600586e30292001a00dc19f006d006603083db01b5005e00183a7196e022428f8176801b003400b80670006011400c801d1a16006a00ec49104760bc426c821904120dec2f9862d09ae0c1c1848b8300e2042405185948037005c006801b00cd006600b80670006003400c86570bfe00ec5c140199a1203ba00bc00d00320b3c1788041006a255400b80231a12007404b402385e2003401180cf01b2043401c4023859e007604f802c802f0bc40068077003a005c085857500060bc400680fb01fe0434022401d801a033c06c8039028e01fa00cc00d003201f400dc0030135006600e802301ce00e2006c0191af6190c5918d09004a0074006801b025e0de402c4025803235ec3218b231a12003400d87a300b2008c665802500cd006e685801b0fa204943ed401b9af6192c2ff848d05e20ec42ac820704a6) (ReplayFast.packedGroup 3 0x34002800b010a06c43be87db026e0034005808503620384280824905e230bc28b883e80170034002800b004201f2005c00b001a001409b85630c862c8c0658007801a001419380068013126400540078e5e157c02c40018a82003c003801f023a003400e85430012011c029800f014e2d3400981ff0cda008c298805500220002009cd23017a0b8412a8b64802300ac0ff801105860102008c2cd04d20052000c00d014e22f4034853b0a62007c0b1809d058600045a1400782c2001a007c00d0a86002402981ff004601e4034853b0a62007408e801f00161b8c057801119b206ac3368013013a0b0c0008b11162e))) (q (ReplayFast.packedGroup 2 0x1b2405f4007801a001400c81990085001600382610012001400b80e0800b0024003800d000a034409b850100161e4c02b872e801704dc2808009000e034422b832700b10026071800f064e1d3a003c00b01c6002c00680050fa6001c005800d026e0214007850105e220bc0048558801f003400287d28017) (q (ReplayFast.packedGroup 1 0x2cc05f4007801a001406d800700b6023a003c005001a006c06e4003800a0f740068005033a018c06280090006001c0824009800a003406e80b701b6) (ReplayFast.packedGroup 0 0xd000a0314002800d000600640038001014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19419 : (runProg 6 (evenMask 217) (s19419,get4 s19419 0) p19419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h47 h63 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u63 (R u47 (R u39 Z2409 39) 47) 63)
  have u45 := (R u63 (R u47 (R u39 Z2415 39) 47) 63)
  have u43 := (R u63 (R u47 (R u39 Z2418 39) 47) 63)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s19419 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5683 u45 45) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z7124 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2494,Z3642⟩,⟨⟨Z225,Z6042,Z225,Z225⟩,⟨Z1336,(R Z7508 u46 46),Z1336,Z1336⟩,(R u117 Z2748 117),(R Z4274 u106 106)⟩,⟨⟨(R u4 Z555 4),Z6370,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1612 32),(R Z7796 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 Z2952 57),(R Z4666 u48 48)⟩,⟨⟨(R u79 Z748 79),(R (R Z6698 u46 46) u64 64),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u47 (R u39 Z1982 39) 47),Z3327,(R Z5392 u45 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5770 u48 48) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1161 87),(R Z7201 u64 64),(R u87 Z1161 87),(R u87 Z1161 87)⟩,(R u121 (R u117 Z2550 117) 121),Z3789⟩,⟨⟨(R u4 Z351 4),(R Z6130 u30 30),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1373,Z7567,Z1373,Z1373⟩,(R u117 Z2781 117),(R Z4381 u106 106)⟩,⟨⟨Z599,Z6462,Z599,Z599⟩,Z1729,(R u124 (R u121 Z3029 121) 124),(R (R Z5094 u45 45) u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z6828 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2081 u103 103),Z3385,(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5819 u45 45) u48 48),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1218 87),(R Z7339 u46 46),(R u87 Z1218 87),(R u87 Z1218 87)⟩,Z2660,Z3868⟩,⟨⟨(R u1 Z396 1),Z6210,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1423,(R Z7669 u46 46),Z1423,Z1423⟩,Z2903,(R Z4498 u102 102)⟩,⟨⟨(R u78 Z681 78),(R Z6534 u30 30),(R u78 Z681 78),(R u78 Z681 78)⟩,(R Z1817 u103 103),(R u124 Z3097 124),(R (R Z5136 u86 86) u102 102)⟩,⟨⟨Z914,(R Z6945 u64 64),Z914,Z914⟩,(R Z2236 u111 111),Z3470,(R (R Z5523 u43 43) u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5970,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,(R (R Z7452 u30 30) u64 64),Z1288,Z1288⟩,(R u124 Z2707 124),(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R Z466 u14 14),Z6298,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1499,(R (R Z7744 u30 30) u46 46),Z1499,Z1499⟩,(R u121 Z2931 121),(R Z4600 u43 43)⟩,⟨⟨(R u78 Z698 78),(R Z6626 u64 64),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u68 Z1857 68),(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z5178 u86 86)⟩,⟨⟨(R u4 Z978 4),(R Z7043 u30 30),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2326,Z3570,(R Z5562 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5689 u48 48) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R (R Z7133 u30 30) u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2498,Z3691⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z6058,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨Z1340,Z7514,Z1340,Z1340⟩,Z2753,Z4292⟩,⟨⟨(R u4 Z563 4),(R Z6398 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z7814 u46 46) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u57 Z2956 57),Z4678⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z6733,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,(R u47 (R u39 Z1995 39) 47),Z3351,(R Z5399 u48 48)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5791 u43 43) u45 45),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1169 87),(R Z7237 u64 64),(R u87 Z1169 87),(R u87 Z1169 87)⟩,Z2581,Z3806⟩,⟨⟨(R u68 Z365 68),(R Z6154 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1377,(R (R Z7596 u30 30) u64 64),Z1377,Z1377⟩,(R u117 (R u87 Z2836 87) 117),Z4402⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z6478 u46 46),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,(R Z1762 u106 106),(R u124 Z3084 124),(R (R Z5103 u86 86) u102 102)⟩,⟨⟨(R u65 Z851 65),Z6850,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2123 121),Z3415,(R Z5477 u43 43)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5826 u45 45),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1242 57),(R Z7384 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2667,Z3876⟩,⟨⟨(R u65 Z421 65),(R Z6232 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1435 124),(R Z7681 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2907,(R (R Z4558 u45 45) u106 106)⟩,⟨⟨(R u78 Z686 78),(R (R Z6554 u30 30) u46 46),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u4 Z1827 4),(R u124 Z3101 124),(R (R Z5151 u86 86) u106 106)⟩,⟨⟨(R Z938 u23 23),Z6986,(R Z938 u23 23),(R Z938 u23 23)⟩,(R Z2240 u111 111),Z3491,(R (R Z5543 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5986,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1315,(R Z7467 u64 64),Z1315,Z1315⟩,(R u53 Z2725 53),(R (R Z4158 u45 45) u86 86)⟩,⟨⟨(R Z514 u15 15),Z6318,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u78 Z1545 78),(R (R Z7755 u30 30) u46 46),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u121 Z2935 121),(R (R Z4622 u45 45) u48 48)⟩,⟨⟨(R u78 Z702 78),(R Z6638 u46 46),(R u78 Z702 78),(R u78 Z702 78)⟩,(R u68 Z1863 68),Z3200,(R Z5332 u45 45)⟩,⟨⟨(R u4 Z986 4),Z7076,(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2342 u111 111),Z3591,(R Z5570 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5757 u43 43) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R Z7151 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2503 u111 111),Z3729⟩,⟨⟨Z334,(R Z6086 u46 46),Z334,Z334⟩,⟨Z1349,(R Z7522 u30 30),Z1349,Z1349⟩,(R u53 Z2757 53),Z4314⟩,⟨⟨(R u68 Z580 68),Z6422,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),(R (R Z7839 u46 46) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2977 121),Z4704⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z6763 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,Z2046,Z3357,(R Z5423 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5798 u43 43) u48 48),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1178 87),(R Z7274 u46 46),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2607,Z3829⟩,⟨⟨(R u68 Z373 68),Z6174,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1390,(R Z7642 u64 64),Z1390,Z1390⟩,(R (R Z2880 u55 55) u64 64),Z4414⟩,⟨⟨(R u78 Z633 78),(R Z6494 u30 30),(R u78 Z633 78),(R u78 Z633 78)⟩,(R Z1789 u43 43),(R u124 Z3088 124),(R Z5109 u86 86)⟩,⟨⟨Z875,(R Z6873 u64 64),Z875,Z875⟩,Z2138,Z3424,(R Z5483 u45 45)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5839 u48 48),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1270 121),(R Z7397 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2693,Z3881⟩,⟨⟨(R u65 Z428 65),Z6250,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7703,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2911,(R Z4566 u106 106)⟩,⟨⟨(R u78 Z690 78),Z6570,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u4 Z1834 4),(R u121 (R u117 Z3136 117) 121),(R (R Z5163 u43 43) u86 86)⟩,⟨⟨Z952,Z7003,Z952,Z952⟩,(R (R (R Z2267 u43 43) u48 48) u60 60),Z3505,(R (R Z5551 u43 43) u45 45)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z6002,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1320,(R Z7484 u46 46),Z1320,Z1320⟩,(R u117 Z2739 117),(R Z4170 u86 86)⟩,⟨⟨(R u79 Z531 79),(R Z6334 u46 46),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z7762 u30 30) u64 64),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u121 Z2939 121),(R Z4641 u45 45)⟩,⟨⟨(R u79 Z733 79),(R Z6658 u46 46),(R u79 Z733 79),(R u79 Z733 79)⟩,(R u53 (R u39 Z1874 39) 53),Z3207,(R (R Z5356 u48 48) u102 102)⟩,⟨⟨(R u68 Z999 68),Z7084,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2347 u111 111),Z3613,(R (R Z5667 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5764 u45 45) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R Z7172 u64 64),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u57 (R u53 Z2512 53) 57),Z3776⟩,⟨⟨(R u4 Z341 4),Z6110,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1368,(R Z7538 u64 64),Z1368,Z1368⟩,(R u53 Z2761 53),Z4346⟩,⟨⟨(R u68 Z589 68),(R Z6448 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u65 Z1700 65),(R u63 (R u57 Z3012 57) 63),(R Z5082 u86 86)⟩,⟨⟨(R u79 Z791 79),(R Z6792 u64 64),(R u79 Z791 79),(R u79 Z791 79)⟩,(R (R Z2077 u102 102) u103 103),Z3376,(R (R Z5445 u43 43) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5809 u43 43),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R Z7292 u64 64),Z1182,Z1182⟩,Z2613,Z3841⟩,⟨⟨Z384,Z6190,Z384,Z384⟩,⟨Z1394,(R (R Z7651 u30 30) u64 64),Z1394,Z1394⟩,Z2894,(R (R Z4480 u43 43) u102 102)⟩,⟨⟨(R u79 Z638 79),(R Z6518 u46 46),(R u79 Z638 79),(R u79 Z638 79)⟩,(R Z1813 u103 103),(R u124 Z3093 124),(R (R (R Z5130 u45 45) u86 86) u102 102)⟩,⟨⟨Z894,Z6890,Z894,Z894⟩,Z2219,Z3430,(R Z5490 u48 48)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5954,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1277 121),(R Z7430 u46 46),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2699,Z3886⟩,⟨⟨Z440,Z6274,Z440,Z440⟩,⟨Z1495,(R Z7723 u46 46),Z1495,Z1495⟩,(R u57 Z2922 57),(R (R Z4590 u43 43) u45 45)⟩,⟨⟨(R u78 Z694 78),Z6606,(R u78 Z694 78),(R u78 Z694 78)⟩,(R u68 Z1848 68),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z5170 u45 45) u86 86)⟩,⟨⟨Z967,(R Z7032 u46 46),Z967,Z967⟩,(R u124 Z2278 124),Z3550,(R Z5557 u43 43)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6022,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1329,(R Z7502 u30 30),Z1329,Z1329⟩,(R u117 Z2743 117),Z4254⟩,⟨⟨Z546,Z6350,Z546,Z546⟩,⟨(R u79 Z1591 79),(R Z7783 u46 46),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 Z2944 121),(R Z4651 u48 48)⟩,⟨⟨(R u79 Z739 79),(R Z6674 u46 46),(R u79 Z739 79),(R u79 Z739 79)⟩,(R (R Z1919 u102 102) u103 103),(R u124 Z3302 124),(R (R Z5382 u43 43) u45 45)⟩,⟨⟨(R u68 Z1008 68),(R Z7114 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2395 u102 102) u106 106),Z3619,(R (R Z5674 u43 43) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5685 u45 45) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),Z7126,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2495,Z3649⟩,⟨⟨Z244,Z6046,Z244,Z244⟩,⟨Z1337,Z7510,Z1337,Z1337⟩,(R u117 Z2750 117),(R Z4278 u43 43)⟩,⟨⟨(R u4 Z557 4),Z6378,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1614 32),Z7797,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2953 57),(R Z4667 u48 48)⟩,⟨⟨(R u79 Z752 79),(R (R Z6700 u46 46) u64 64),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u39 Z1984 39),Z3331,(R Z5393 u45 45)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5772 u48 48) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1163 87),(R Z7226 u64 64),(R u87 Z1163 87),(R u87 Z1163 87)⟩,(R u121 (R u117 Z2551 117) 121),Z3799⟩,⟨⟨(R u4 Z352 4),Z6138,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1374,Z7576,Z1374,Z1374⟩,(R u117 Z2784 117),(R Z4383 u106 106)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6466,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,Z1734,(R u121 Z3039 121),(R (R Z5095 u48 48) u86 86)⟩,⟨⟨(R u65 Z840 65),Z6833,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2082 u102 102),Z3386,(R (R Z5473 u43 43) u45 45)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5821 u45 45) u48 48),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z7342 u64 64),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2661,Z3873⟩,⟨⟨(R u1 Z398 1),Z6214,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1424 124),(R Z7672 u64 64),(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2904,(R Z4506 u102 102)⟩,⟨⟨(R u78 Z682 78),(R Z6538 u30 30),(R u78 Z682 78),(R u78 Z682 78)⟩,Z1818,(R u124 Z3098 124),(R (R (R Z5148 u43 43) u86 86) u106 106)⟩,⟨⟨(R Z915 u86 86),Z6976,(R Z915 u86 86),(R Z915 u86 86)⟩,(R Z2237 u111 111),Z3471,(R (R Z5524 u45 45) u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5974,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,(R Z7457 u46 46),Z1302,Z1302⟩,(R u124 Z2709 124),(R (R Z4144 u86 86) u102 102)⟩,⟨⟨(R u78 Z472 78),Z6302,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u78 Z1532 78),(R (R Z7747 u30 30) u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u121 Z2932 121),(R Z4602 u43 43)⟩,⟨⟨(R u78 Z699 78),(R Z6628 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u68 Z1859 68),(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z5179 u86 86)⟩,⟨⟨(R u4 Z980 4),(R Z7052 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2328,Z3575,(R Z5564 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5691 u48 48) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z7136 u30 30) u64 64),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,Z2499,Z3725⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z6070,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1341,(R Z7518 u46 46),Z1341,Z1341⟩,(R u53 Z2754 53),Z4294⟩,⟨⟨(R u4 Z564 4),(R Z6400 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z7821,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u124 (R u121 Z2973 121) 124),Z4686⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z6740,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,Z2030,Z3352,(R Z5401 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5792 u43 43) u45 45),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1172 87),(R Z7244 u46 46),(R u87 Z1172 87),(R u87 Z1172 87)⟩,Z2582,Z3823⟩,⟨⟨(R u68 Z366 68),Z6162,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1378,Z7637,Z1378,Z1378⟩,(R u117 (R u87 Z2845 87) 117),Z4404⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z6486,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,(R (R Z1763 u102 102) u106 106),(R u124 Z3085 124),(R (R Z5105 u86 86) u106 106)⟩,⟨⟨(R u65 Z854 65),Z6857,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2125 121),Z3417,(R Z5479 u43 43)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5828 u45 45),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1248 57),(R Z7387 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2672,Z3877⟩,⟨⟨(R u65 Z422 65),Z6234,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1436 124),(R (R Z7684 u46 46) u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2908,(R (R Z4559 u45 45) u106 106)⟩,⟨⟨(R u78 Z687 78),(R Z6562 u30 30),(R u78 Z687 78),(R u78 Z687 78)⟩,(R u4 Z1828 4),(R u124 Z3102 124),(R (R Z5153 u86 86) u106 106)⟩,⟨⟨(R Z940 u23 23),(R Z6991 u64 64),(R Z940 u23 23),(R Z940 u23 23)⟩,(R Z2241 u111 111),Z3498,(R (R Z5544 u48 48) u106 106)⟩⟩,⟨⟨⟨Z175,(R Z5990 u30 30),Z175,Z175⟩,⟨Z1316,(R Z7475 u46 46),Z1316,Z1316⟩,(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R Z4162 u48 48) u86 86)⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z6322,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z7758 u30 30) u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u121 Z2936 121),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨(R u78 Z703 78),Z6646,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u68 Z1864 68),Z3204,(R (R Z5353 u102 102) u106 106)⟩,⟨⟨(R u4 Z987 4),(R Z7078 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2344 u111 111),Z3593,(R (R (R Z5664 u45 45) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5761 u45 45) u48 48) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R Z7162 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2504 u111 111),Z3732⟩,⟨⟨(R u4 Z335 4),Z6094,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R (R Z7530 u30 30) u64 64),Z1358,Z1358⟩,(R u53 Z2758 53),(R Z4322 u102 102)⟩,⟨⟨(R u68 Z581 68),Z6426,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),(R Z7842 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2979 121),Z4714⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z6781,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,(R Z2056 u48 48),Z3372,(R Z5424 u48 48)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5800 u43 43) u48 48),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1179 87),(R Z7282 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2608,Z3830⟩,⟨⟨(R u68 Z377 68),Z6178,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1391,(R Z7644 u30 30),Z1391,Z1391⟩,(R (R Z2881 u55 55) u64 64),Z4415⟩,⟨⟨(R u78 Z634 78),Z6502,(R u78 Z634 78),(R u78 Z634 78)⟩,Z1794,(R u124 Z3090 124),(R Z5113 u86 86)⟩,⟨⟨Z877,(R Z6879 u46 46),Z877,Z877⟩,Z2145,Z3425,(R Z5484 u45 45)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5843 u48 48),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1271 121),(R Z7401 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u124 Z2694 124),Z3882⟩,⟨⟨(R u65 Z430 65),(R Z6254 u30 30),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7704 u64 64),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2914 57),(R Z4567 u106 106)⟩,⟨⟨(R u78 Z691 78),Z6578,(R u78 Z691 78),(R u78 Z691 78)⟩,(R u4 Z1836 4),(R u121 (R u117 Z3148 117) 121),(R (R (R Z5165 u45 45) u48 48) u86 86)⟩,⟨⟨(R u87 Z954 87),(R Z7021 u64 64),(R u87 Z954 87),(R u87 Z954 87)⟩,(R (R Z2268 u48 48) u60 60),Z3527,(R (R Z5552 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6006,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1325,(R (R Z7485 u46 46) u64 64),Z1325,Z1325⟩,(R u117 Z2740 117),(R Z4174 u86 86)⟩,⟨⟨(R u79 Z532 79),Z6342,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u121 Z2940 121),(R Z4642 u45 45)⟩,⟨⟨(R u79 Z734 79),Z6666,(R u79 Z734 79),(R u79 Z734 79)⟩,(R u53 Z1881 53),Z3209,(R (R Z5374 u45 45) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z7087,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u78 Z2378 78),Z3614,(R (R Z5668 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5766 u45 45) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1157 87),(R Z7178 u30 30),(R u87 Z1157 87),(R u87 Z1157 87)⟩,(R u57 (R u53 Z2518 53) 57),Z3778⟩,⟨⟨(R u4 Z345 4),Z6118,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1369,(R Z7545 u64 64),Z1369,Z1369⟩,(R u53 Z2762 53),Z4350⟩,⟨⟨(R u68 Z590 68),Z6450,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u65 Z1703 65),(R u57 Z3014 57),(R (R Z5090 u86 86) u102 102)⟩,⟨⟨(R u79 Z793 79),Z6821,(R u79 Z793 79),(R u79 Z793 79)⟩,(R (R Z2078 u102 102) u103 103),Z3380,(R (R Z5446 u45 45) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5812 u43 43),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),(R Z7306 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2623,Z3854⟩,⟨⟨Z387,(R Z6194 u30 30),Z387,Z387⟩,⟨(R u32 Z1395 32),(R Z7656 u46 46),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2899,(R (R Z4482 u45 45) u102 102)⟩,⟨⟨(R u79 Z640 79),Z6526,(R u79 Z640 79),(R u79 Z640 79)⟩,(R Z1814 u103 103),(R u124 Z3094 124),(R (R (R Z5131 u48 48) u86 86) u102 102)⟩,⟨⟨Z899,Z6910,Z899,Z899⟩,Z2224,Z3441,(R Z5492 u48 48)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5958,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1279 121),(R Z7433 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u124 Z2700 124),(R Z4126 u86 86)⟩,⟨⟨(R Z461 u14 14),(R Z6278 u46 46),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1496,(R Z7728 u46 46),Z1496,Z1496⟩,(R u57 Z2927 57),(R (R Z4592 u43 43) u45 45)⟩,⟨⟨(R u78 Z695 78),Z6610,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u68 Z1851 68),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z5172 u48 48) u86 86)⟩,⟨⟨Z970,(R (R Z7033 u46 46) u64 64),Z970,Z970⟩,(R u124 Z2285 124),Z3563,(R (R Z5559 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6026 u64 64),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1330,Z7504,Z1330,Z1330⟩,(R u117 Z2744 117),Z4256⟩,⟨⟨(R u4 Z548 4),Z6354,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z7786 u64 64),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,(R u121 Z2945 121),(R Z4652 u48 48)⟩,⟨⟨(R u79 Z742 79),(R Z6686 u64 64),(R u79 Z742 79),(R u79 Z742 79)⟩,Z1928,(R u124 Z3307 124),(R Z5388 u43 43)⟩,⟨⟨(R u68 Z1010 68),(R Z7117 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2491,Z3620,(R (R Z5675 u43 43) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5687 u48 48) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1018,(R Z7127 u64 64),Z1018,Z1018⟩,Z2496,Z3651⟩,⟨⟨(R Z249 u14 14),Z6050,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1338,(R Z7511 u64 64),Z1338,Z1338⟩,(R u117 Z2751 117),(R Z4286 u48 48)⟩,⟨⟨(R u4 Z560 4),(R Z6386 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1623 32),Z7801,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z2954 57),Z4674⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z6710 u64 64),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,(R u47 (R u39 Z1986 39) 47),Z3339,(R Z5395 u45 45)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5774 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1164 87),(R Z7228 u30 30),(R u87 Z1164 87),(R u87 Z1164 87)⟩,Z2560,Z3801⟩,⟨⟨(R u4 Z353 4),Z6146,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1375,(R Z7577 u64 64),Z1375,Z1375⟩,(R (R Z2805 u86 86) u102 102),(R Z4386 u43 43)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z6470,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,(R (R Z1760 u102 102) u106 106),(R u121 Z3040 121),(R Z5096 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z6838 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2083,Z3412,(R Z5475 u43 43)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5823 u45 45),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1235,(R (R Z7361 u30 30) u64 64),Z1235,Z1235⟩,Z2665,Z3874⟩,⟨⟨(R u65 Z415 65),(R Z6218 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1429 124),(R Z7674 u46 46),(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2905,(R (R Z4554 u43 43) u106 106)⟩,⟨⟨(R u78 Z684 78),(R Z6546 u30 30),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u4 Z1822 4),(R u124 Z3099 124),(R (R (R Z5149 u45 45) u86 86) u106 106)⟩,⟨⟨(R Z916 u86 86),(R Z6978 u46 46),(R Z916 u86 86),(R Z916 u86 86)⟩,(R Z2238 u111 111),Z3472,(R (R Z5525 u48 48) u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5978,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1310 u30 30),(R Z7460 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u124 Z2710 124),(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R Z490 u106 106),Z6306,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1533,(R (R Z7753 u30 30) u64 64),Z1533,Z1533⟩,(R u121 Z2933 121),(R Z4606 u43 43)⟩,⟨⟨(R u78 Z700 78),Z6630,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u68 Z1860 68),Z3197,(R Z5181 u86 86)⟩,⟨⟨(R u4 Z982 4),(R Z7058 u30 30),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2330,Z3581,(R Z5567 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5693 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z7143,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,Z2500,Z3726⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z6074,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1346,Z7520,Z1346,Z1346⟩,(R u53 Z2755 53),Z4298⟩,⟨⟨(R u4 Z566 4),Z6402,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z7822 u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u124 (R u121 Z2974 121) 124),Z4694⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6742,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R u39 Z2033 39),Z3353,(R Z5421 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5794 u43 43) u45 45),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1176 87),(R Z7252 u30 30),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2585,Z3826⟩,⟨⟨(R u68 Z367 68),(R Z6166 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1388,(R Z7639 u46 46),Z1388,Z1388⟩,Z2859,Z4406⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z6490 u64 64),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,(R (R Z1764 u102 102) u106 106),(R u124 Z3086 124),(R (R Z5107 u45 45) u86 86)⟩,⟨⟨Z859,Z6861,Z859,Z859⟩,(R u121 Z2126 121),Z3420,(R (R Z5481 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5830 u45 45),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1265 121),(R Z7393 u46 46),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2690 u60 60),Z3879⟩,⟨⟨(R u65 Z424 65),Z6238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1441 u96 96),(R Z7687 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2909,(R (R Z4562 u48 48) u106 106)⟩,⟨⟨(R u78 Z688 78),(R (R Z6566 u30 30) u64 64),(R u78 Z688 78),(R u78 Z688 78)⟩,(R u4 Z1831 4),(R u124 Z3103 124),(R (R (R Z5157 u43 43) u45 45) u86 86)⟩,⟨⟨(R u87 Z948 87),(R (R Z6997 u30 30) u46 46),(R u87 Z948 87),(R u87 Z948 87)⟩,(R (R Z2264 u43 43) u48 48),Z3500,(R Z5545 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5994,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1317,(R Z7478 u64 64),Z1317,Z1317⟩,(R u117 Z2737 117),(R Z4166 u86 86)⟩,⟨⟨(R u79 Z525 79),Z6326,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1553,(R (R Z7759 u30 30) u46 46),Z1553,Z1553⟩,(R u121 Z2937 121),(R Z4626 u45 45)⟩,⟨⟨(R u78 Z704 78),(R Z6652 u64 64),(R u78 Z704 78),(R u78 Z704 78)⟩,Z1865,Z3205,(R (R Z5354 u43 43) u102 102)⟩,⟨⟨(R u4 Z989 4),(R Z7081 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2345 u111 111),Z3594,(R (R (R Z5665 u48 48) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5762 u45 45) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z7168 u46 46),Z1088,Z1088⟩,(R Z2505 u111 111),Z3756⟩,⟨⟨(R u4 Z339 4),(R Z6098 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1363,(R Z7535 u46 46),Z1363,Z1363⟩,(R u53 Z2759 53),(R Z4330 u106 106)⟩,⟨⟨(R u68 Z586 68),Z6430,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),(R (R Z7845 u46 46) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2981 121),(R (R Z5076 u86 86) u102 102)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6787,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,Z2073,Z3373,Z5429⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5802 u43 43),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1180 87),(R Z7288 u46 46),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2610,Z3832⟩,⟨⟨(R u68 Z378 68),Z6182,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1392,(R Z7647 u30 30),Z1392,Z1392⟩,(R (R Z2883 u55 55) u64 64),(R (R Z4475 u102 102) u106 106)⟩,⟨⟨(R u78 Z635 78),Z6510,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1799,(R u124 Z3091 124),(R (R (R Z5128 u86 86) u102 102) u106 106)⟩,⟨⟨Z882,(R (R Z6880 u46 46) u64 64),Z882,Z882⟩,Z2151,Z3427,(R Z5486 u45 45)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5845 u48 48),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1274 121),Z7416,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u124 Z2697 124),Z3883⟩,⟨⟨(R u65 Z431 65),Z6262,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7708 u46 46),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2918 57),(R Z4574 u106 106)⟩,⟨⟨(R u78 Z692 78),(R Z6600 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u4 Z1837 4),(R u121 (R u117 Z3149 117) 121),(R (R Z5166 u45 45) u86 86)⟩,⟨⟨(R u87 Z956 87),(R Z7023 u46 46),(R u87 Z956 87),(R u87 Z956 87)⟩,(R u124 Z2274 124),Z3530,(R Z5554 u43 43)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6010,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1326,(R Z7488 u64 64),Z1326,Z1326⟩,(R u117 Z2741 117),(R Z4175 u86 86)⟩,⟨⟨(R u79 Z538 79),(R Z6346 u64 64),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u63 Z1566 63),(R (R Z7768 u30 30) u64 64),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2942 121),(R Z4643 u45 45)⟩,⟨⟨(R u79 Z736 79),(R Z6670 u64 64),(R u79 Z736 79),(R u79 Z736 79)⟩,(R u117 Z1914 117),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z5375 u48 48) u106 106)⟩,⟨⟨(R u68 Z1004 68),Z7107,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u78 Z2384 78),Z3615,(R (R Z5670 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5768 u48 48) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1158 87),(R Z7187 u64 64),(R u87 Z1158 87),(R u87 Z1158 87)⟩,(R u121 (R u117 Z2538 117) 121),Z3780⟩,⟨⟨(R u4 Z346 4),Z6122,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1370,(R Z7562 u46 46),Z1370,Z1370⟩,(R u53 Z2763 53),Z4354⟩,⟨⟨(R u68 Z592 68),(R Z6454 u30 30),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1706,(R u124 (R u121 Z3027 121) 124),(R (R Z5092 u86 86) u106 106)⟩,⟨⟨(R u78 Z797 78),Z6823,(R u78 Z797 78),(R u78 Z797 78)⟩,(R (R Z2079 u102 102) u103 103),Z3382,(R (R Z5465 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5817 u45 45) u48 48),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1205 u23 23),(R Z7333 u30 30),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R Z2634 u55 55),Z3861⟩,⟨⟨(R u1 Z389 1),Z6202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u60 60),(R Z7659 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2900,(R (R Z4488 u48 48) u102 102)⟩,⟨⟨(R u79 Z641 79),(R Z6530 u64 64),(R u79 Z641 79),(R u79 Z641 79)⟩,Z1815,(R u124 Z3095 124),(R (R Z5133 u86 86) u102 102)⟩,⟨⟨(R Z911 u86 86),Z6934,(R Z911 u86 86),(R Z911 u86 86)⟩,Z2225,Z3446,Z5494⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5962,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R Z7440 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u124 Z2701 124),(R Z4130 u86 86)⟩,⟨⟨(R Z462 u14 14),(R Z6290 u64 64),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1497,(R (R Z7729 u46 46) u64 64),Z1497,Z1497⟩,(R (R u57 Z2929 57) u61 61),(R (R Z4596 u43 43) u48 48)⟩,⟨⟨(R u78 Z696 78),(R Z6614 u46 46),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u68 Z1853 68),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R Z5174 u48 48) u86 86)⟩,⟨⟨(R u4 Z973 4),Z7038,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u124 Z2287 124),Z3566,(R Z5560 u45 45)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6028 u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1331,Z7506,Z1331,Z1331⟩,(R u117 Z2745 117),Z4258⟩,⟨⟨(R u4 Z551 4),Z6358,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z7792 u46 46),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,Z2946,(R Z4658 u48 48)⟩,⟨⟨(R u79 Z743 79),(R Z6688 u64 64),(R u79 Z743 79),(R u79 Z743 79)⟩,Z1937,(R (R Z3314 u96 96) u127 127),(R (R Z5390 u45 45) u48 48)⟩,⟨⟨(R u68 Z1012 68),Z7121,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2492,Z3637,(R (R Z5678 u43 43) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5688 u48 48) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z7132 u30 30),Z1023,Z1023⟩,Z2497,Z3675⟩,⟨⟨(R Z250 u14 14),Z6054,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1339,(R Z7512 u30 30),Z1339,Z1339⟩,(R u117 Z2752 117),Z4290⟩,⟨⟨(R u4 Z561 4),Z6394,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z7806,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u57 Z2955 57),Z4676⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z6712 u64 64),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,(R u47 (R u39 Z1988 39) 47),Z3341,(R Z5397 u48 48)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5789 u43 43) u45 45) u48 48),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1165 87),(R Z7234 u46 46),(R u87 Z1165 87),(R u87 Z1165 87)⟩,Z2576,Z3803⟩,⟨⟨(R u68 Z361 68),Z6150,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1376,Z7586,Z1376,Z1376⟩,(R u117 Z2833 117),Z4398⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z6474,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,(R Z1761 u102 102),(R u121 Z3041 121),(R Z5097 u86 86)⟩,⟨⟨(R u65 Z845 65),(R (R Z6847 u30 30) u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2121 121),Z3413,(R Z5476 u43 43)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5824 u45 45),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1239 57),(R Z7376 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2666,Z3875⟩,⟨⟨(R u65 Z418 65),(R Z6230 u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1430 124),(R Z7677 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2906,(R (R Z4556 u43 43) u106 106)⟩,⟨⟨(R u78 Z685 78),(R Z6550 u30 30),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u4 Z1825 4),(R u124 Z3100 124),(R (R (R Z5150 u48 48) u86 86) u106 106)⟩,⟨⟨Z917,(R Z6981 u64 64),Z917,Z917⟩,Z2239,Z3488,(R Z5526 u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5982,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1311 u30 30),(R Z7464 u46 46),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2715,(R (R Z4154 u43 43) u86 86)⟩,⟨⟨Z493,(R Z6310 u30 30),Z493,Z493⟩,⟨(R u78 Z1536 78),(R Z7754 u30 30),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u121 Z2934 121),(R Z4614 u43 43)⟩,⟨⟨(R u78 Z701 78),Z6634,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u68 Z1862 68),Z3199,(R Z5319 u45 45)⟩,⟨⟨(R u4 Z984 4),Z7071,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2339,Z3589,(R Z5568 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5754 u43 43) u48 48) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z7148 u46 46),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,(R Z2502 u111 111),Z3727⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z6078,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1347,(R Z7521 u64 64),Z1347,Z1347⟩,(R u53 Z2756 53),Z4306⟩,⟨⟨(R u68 Z574 68),Z6418,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z7832 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 (R u121 Z2976 121) 124),Z4702⟩,⟨⟨Z758,(R Z6754 u30 30),Z758,Z758⟩,(R u39 Z2040 39),Z3355,(R Z5422 u43 43)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5797 u43 43) u48 48),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1177 87),(R (R Z7256 u30 30) u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2602,Z3827⟩,⟨⟨(R u68 Z372 68),(R Z6168 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1389,Z7641,Z1389,Z1389⟩,Z2878,Z4413⟩,⟨⟨(R u78 Z631 78),(R Z6492 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1765,(R u124 Z3087 124),(R (R Z5108 u48 48) u86 86)⟩,⟨⟨Z864,(R Z6870 u46 46),Z864,Z864⟩,(R u121 Z2128 121),Z3422,(R Z5482 u45 45)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5833 u45 45),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1268 121),(R (R Z7394 u46 46) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2692 u60 60),Z3880⟩,⟨⟨(R u65 Z427 65),Z6246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z7696 u30 30) u64 64),Z1447,Z1447⟩,Z2910,(R (R Z4564 u48 48) u106 106)⟩,⟨⟨(R u78 Z689 78),(R (R Z6568 u30 30) u64 64),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u4 Z1833 4),(R u124 Z3104 124),(R (R (R Z5158 u43 43) u48 48) u86 86)⟩,⟨⟨(R u87 Z950 87),(R (R Z7000 u30 30) u64 64),(R u87 Z950 87),(R u87 Z950 87)⟩,(R (R Z2266 u43 43) u60 60),Z3501,(R Z5547 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5998,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1319,(R Z7482 u64 64),Z1319,Z1319⟩,(R u117 Z2738 117),(R Z4168 u86 86)⟩,⟨⟨(R u79 Z526 79),Z6330,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1554 32),(R Z7761 u30 30),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2938 121),(R Z4628 u45 45)⟩,⟨⟨(R u79 Z732 79),Z6654,(R u79 Z732 79),(R u79 Z732 79)⟩,Z1871,Z3206,(R (R Z5355 u45 45) u102 102)⟩,⟨⟨(R u4 Z990 4),Z7083,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2346,Z3596,(R (R Z5666 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5763 u45 45) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R (R Z7169 u46 46) u64 64),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2506,Z3775⟩,⟨⟨(R u4 Z340 4),(R Z6100 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1364,Z7537,Z1364,Z1364⟩,(R u53 Z2760 53),(R Z4338 u45 45)⟩,⟨⟨(R u68 Z587 68),Z6442,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),(R (R Z7851 u46 46) u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 (R u57 Z3010 57) 63),(R (R Z5080 u45 45) u86 86)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z6789 u46 46),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,Z2076,Z3375,(R (R Z5444 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5807 u43 43),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1181 87),(R (R Z7289 u46 46) u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2611,Z3837⟩,⟨⟨(R u68 Z379 68),Z6186,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1393,(R Z7650 u30 30),Z1393,Z1393⟩,Z2893,(R (R Z4478 u43 43) u102 102)⟩,⟨⟨(R u79 Z637 79),Z6514,(R u79 Z637 79),(R u79 Z637 79)⟩,Z1805,(R u124 Z3092 124),(R (R (R Z5129 u43 43) u86 86) u102 102)⟩,⟨⟨Z888,(R Z6883 u64 64),Z888,Z888⟩,Z2217,Z3428,(R Z5488 u48 48)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5848 u48 48),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1276 121),Z7428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2698,Z3884⟩,⟨⟨Z436,Z6270,Z436,Z436⟩,⟨Z1476,(R Z7719 u46 46),Z1476,Z1476⟩,(R u57 Z2920 57),(R Z4582 u106 106)⟩,⟨⟨(R u78 Z693 78),Z6602,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u4 Z1838 4),Z3158,(R (R Z5168 u45 45) u86 86)⟩,⟨⟨(R u87 Z961 87),(R Z7026 u64 64),(R u87 Z961 87),(R u87 Z961 87)⟩,(R u124 Z2276 124),Z3531,(R Z5555 u43 43)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6014 u46 46),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1328,Z7501,Z1328,Z1328⟩,(R u117 Z2742 117),(R Z4182 u86 86)⟩,⟨⟨Z543,(R Z6348 u64 64),Z543,Z543⟩,⟨(R u87 Z1590 87),(R Z7775 u64 64),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u121 Z2943 121),(R Z4650 u48 48)⟩,⟨⟨(R u79 Z737 79),(R Z6672 u64 64),(R u79 Z737 79),(R u79 Z737 79)⟩,(R u117 Z1917 117),(R u124 Z3301 124),(R Z5378 u106 106)⟩,⟨⟨(R u68 Z1006 68),Z7112,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u78 Z2390 78),Z3617,(R (R (R Z5673 u43 43) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5769 u48 48) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1160 87),Z7191,(R u87 Z1160 87),(R u87 Z1160 87)⟩,(R u121 (R u117 Z2544 117) 121),Z3784⟩,⟨⟨(R u4 Z347 4),Z6126,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1372,(R (R Z7563 u46 46) u64 64),Z1372,Z1372⟩,(R u117 Z2780 117),Z4362⟩,⟨⟨Z595,Z6458,Z595,Z595⟩,Z1712,(R u124 (R u121 Z3028 121) 124),(R (R Z5093 u43 43) u86 86)⟩,⟨⟨(R u78 Z799 78),(R Z6825 u46 46),(R u78 Z799 78),(R u78 Z799 78)⟩,(R (R Z2080 u102 102) u103 103),Z3384,(R (R Z5466 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5818 u45 45) u48 48),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1215 87),Z7337,(R u87 Z1215 87),(R u87 Z1215 87)⟩,(R Z2635 u55 55),Z3866⟩,⟨⟨(R u1 Z392 1),Z6206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1422,(R Z7666 u64 64),Z1422,Z1422⟩,Z2902,(R Z4490 u102 102)⟩,⟨⟨(R u78 Z679 78),(R Z6532 u64 64),(R u78 Z679 78),(R u78 Z679 78)⟩,(R Z1816 u103 103),(R u124 Z3096 124),(R (R Z5134 u86 86) u102 102)⟩,⟨⟨(R Z913 u86 86),Z6940,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2230,Z3469,(R (R Z5522 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5966,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1282,(R Z7443 u64 64),Z1282,Z1282⟩,(R u124 Z2703 124),(R Z4134 u86 86)⟩,⟨⟨Z464,Z6294,Z464,Z464⟩,⟨Z1498,(R (R Z7740 u30 30) u64 64),Z1498,Z1498⟩,(R u121 Z2930 121),(R Z4598 u43 43)⟩,⟨⟨(R u78 Z697 78),Z6622,(R u78 Z697 78),(R u78 Z697 78)⟩,(R u68 Z1854 68),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R Z5176 u48 48) u86 86)⟩,⟨⟨(R u4 Z976 4),Z7042,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2290 u106 106),Z3568,(R Z5561 u45 45)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6034,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1335,Z7507,Z1335,Z1335⟩,(R u117 Z2747 117),(R Z4266 u102 102)⟩,⟨⟨(R u4 Z554 4),(R Z6362 u30 30),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),(R (R Z7793 u46 46) u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z2951 57),(R Z4665 u48 48)⟩,⟨⟨(R u79 Z745 79),(R Z6694 u46 46),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z1945 u46 46),Z3325,(R Z5391 u45 45)⟩,⟨⟨(R u68 Z1013 68),Z7122,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2493,Z3641,(R (R (R Z5680 u45 45) u48 48) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19419 ok19419)
