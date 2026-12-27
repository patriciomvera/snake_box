import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s33988 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506533) (lf 1044939579503476792) (lf 155659)) (node (lf 11342766245) (lf 1008918473160097838) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 8486529214475047567450) (lf 44535388921869) (lf 44535388921869)) (node (lf 925805) (lf 792711605917188110) (lf 925805) (lf 925805))) (node (node (lf 5033385995) (lf 125353251864622) (lf 5033385995) (lf 5033385995)) (node (lf 12550824083) (lf 9371864822732938641460) (lf 12550824083) (lf 12550824083)) (node (lf 6241853523) (lf 1022408384810631188) (lf 6241853523) (lf 6241853523)) (node (lf 16980549813) (lf 999913476418306068) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 963872583899070522) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974297) (lf 8486484158687564480566) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331803290) (lf 1022418282294476848) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17047617760) (lf 999917874867535898) (lf 17047617760) (lf 17047617760))) (node (node (lf 2214813719) (lf 1026943869269082208) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 1080976068271784012) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 127558583386204) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 999913477492047908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3457393) (lf 122058542907452) (lf 1335443)) (node (lf 12550758563) (lf 1135024762163740718) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 9372081019704308629600) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 7674728318260832927758) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 918833289090400308) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 8855419039062914973748) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1022435872735952918) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 6936768487716607623190) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 1144016568994218042) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 9372026953419035902006) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612375) (lf 846777891659677752) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 792721501521838112) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 1144039658738401380) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 8412724216084984234060) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 999895883695128588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 855785096081768496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 581639) (lf 3187075) (lf 108864402587718) (lf 581639)) (node (lf 11142328842871013457958) (lf 1080990361923141678) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843434573) (lf 1022413881831981068) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 6493947549655459119124) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 1080962874132037637) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1022408385615937568) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 104463671722006) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 1144026463994478597) (lf 12416393365) (lf 12416393365)) (node (lf 499765) (lf 1135009369000886330) (lf 499765) (lf 499765)) (node (lf 123710025179345) (lf 1022424880169648188) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 936853186835775520) (lf 3195173) (lf 3195173))) (node (node (lf 125906229469349) (lf 819754091852234798) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1135024762163740750) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 6124994650483552600078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260753) (lf 891817191635730480) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187973) (lf 9060335621) (lf 999917877820325958) (lf 1187973)) (node (lf 131953274978448) (lf 837768491972378676) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080987069898653896) (lf 792711606386950158) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 679987) (lf 792714904452071444) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 1008906381149601846) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 9298077847537477845046) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1022424878559035428) (lf 123159866687688) (lf 123159866687688)) (node (lf 210015244730486) (lf 999887088541499418) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 981886983751221386) (lf 1008923973201428566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094107681) (lf 9298167921729048674362) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 1044959921273897028) (lf 1892579) (lf 1892579)) (node (lf 3440943) (lf 1044923081460252704) (lf 3440943) (lf 3440943))) (node (node (lf 127005875298467) (lf 1080963973643681838) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 8855419057754612645974) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125)) (node (lf 3539291) (lf 999917876343930928) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 891813887463702584) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1135019264605519918) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 8855473103149164445786) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 7305739393590442262542) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 131950455947310) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579221) (lf 1026919677798498356) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241804309) (lf 1022424877485293588) (lf 6241804309) (lf 6241804309)) (node (lf 1040503) (lf 7674539171474529533974) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 1237015) (lf 1237015)) (node (lf 833265998702641304) (lf 8412724203990356328502) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555817037) (lf 1130506872374657072) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293443) (lf 7305649331493499338784) (lf 3293443) (lf 3293443))) (node (node (lf 157232310468630) (lf 1080987064797626464) (lf 157232310468630) (lf 157232310468630)) (node (lf 97926681079912863791333380) (lf 8265105227498765598796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 999880490532110348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 6936768496512700645414) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3359091) (lf 999906882032795708) (lf 106501)) (node (lf 3288637453) (lf 1035947767908483118) (lf 3288637453) (lf 3288637453)) (node (lf 1062963875027697804) (lf 9298240002412830916708) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 999907978457432078) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174434898054) (lf 963869282075574277) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 8855446060660679245876) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 1022405086678351898) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986815065) (lf 999895884366217238) (lf 7986815065) (lf 7986815065))) (node (node (lf 5972893719) (lf 981896878013235276) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 8043699252721969889338) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139653010940118) (lf 124807321944120) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326221) (lf 855785095008026656) (lf 3326221) (lf 3326221))) (node (node (lf 12013838499) (lf 1135033558256893957) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161893) (lf 999900281741705228) (lf 7584161893) (lf 7584161893)) (node (lf 3293511) (lf 828759094633889840) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 3416479) (lf 122059750883408) (lf 1630343)) (node (lf 11142328842320922066958) (lf 1144052852273938478) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418129) (lf 1022424876948422668) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177937) (lf 7305631310497920057364) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805715087) (lf 1135006071204577332) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091763) (lf 8264979114614571089974) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 124807321747488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 7674737329858134196246) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 119855827861582) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 8855401027962940342330) (lf 12685107381) (lf 12685107381)) (node (lf 123710025113761) (lf 124809469460540) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7674728328156437577760) (lf 3162407) (lf 3162407))) (node (node (lf 1026919682161262724) (lf 963869282075574318) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1080983764853276750) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 7674521152677973508110) (lf 909421) (lf 909421)) (node (lf 3424597) (lf 122058542809136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253521) (lf 98964972404782) (lf 999917878491414608) (lf 1253521)) (node (lf 3959873587) (lf 8412553066105004310580) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898621072) (lf 1022424877082640398) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007267) (lf 7969822183543728963604) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1035927976698888199) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1026920777310126134) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 1044959919126413348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783935) (lf 7969786158045244817434) (lf 17114783935) (lf 17114783935))) (node (node (lf 10403094669) (lf 1080981567373705302) (lf 10403094669) (lf 10403094669)) (node (lf 175925887434784) (lf 9298185936127558189114) (lf 175925887434784) (lf 175925887434784)) (node (lf 57731139018789) (lf 124809469542470) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277107) (lf 855780697229885476) (lf 3277107) (lf 3277107))) (node (node (lf 1035927981128999046) (lf 102259816349742) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107537483) (lf 9298167937122211463254) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 738668410388643854) (lf 1958115) (lf 1958115)) (node (lf 3318163) (lf 855787295641927736) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 972878680756518968) (lf 1597573)) (node (lf 15637815465) (lf 125351037091886) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 9372026973210245202010) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 7231970431693979353102) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 139646903238702) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 8043744285419708792884) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241689621) (lf 124804502618132) (lf 6241689621) (lf 6241689621)) (node (lf 8523800679) (lf 855771900197208086) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1080966174210916410) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064487979) (lf 8486529194683838267446) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 1022425978875985968) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 7674593220167616217120) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 1144037459715145824) (lf 270361) (lf 270361)) (node (lf 918844288368394372) (lf 9298122895628379537484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 855774098549407756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 7305739406784581795878) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 3252619) (lf 999913479102660668) (lf 1155205)) (node (lf 11068532865974057386020) (lf 1026943867054456878) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 44535523106831) (lf 9372026979807314968678) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 972855591012335630) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 981883680853491719) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 8855464075059188760628) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 1022418280818081818) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105719896) (lf 999900282412793878) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 3825475609) (lf 1008918475777507404) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 8855355991966666555450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800609) (lf 1022435875017654328) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277077) (lf 828750298540867616) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1144040757645852677) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8855473095452583051340) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 999913475881435148) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457357) (lf 7231970450385677025328) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335897) (lf 3539325) (lf 127556100358236) (lf 335897)) (node (lf 7583703087) (lf 7896026217641687826484) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 124809469067276) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 6493992585651732906004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456909) (lf 837769595309211702) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 9297996782744185028662) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1022435873407041568) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050138345532) (lf 999913476552523798) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3959644171) (lf 126452897726542) (lf 3959644171) (lf 3959644171)) (node (lf 138551150198964) (lf 8412697184591615311930) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 118760007295064) (lf 15101272225) (lf 15101272225)) (node (lf 3326247) (lf 891800693324169248) (lf 3326247) (lf 3326247))) (node (node (lf 56628003266595) (lf 1080962874132037678) (lf 56628003266595) (lf 56628003266595)) (node (lf 13490512069) (lf 1135030259721961550) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 855768601125404686) (lf 892971) (lf 892971)) (node (lf 3359063) (lf 882802290162434096) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646745) (lf 102263507337262) (lf 1044953867785830488) (lf 1646745)) (node (lf 12282405043) (lf 9371783757939645825076) (lf 12282405043) (lf 12282405043)) (node (lf 745555) (lf 1022435872199081998) (lf 745555) (lf 745555)) (node (lf 2023635) (lf 7969840197942238478356) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191374874) (lf 1022420480646676518) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9408965512754617893054) (lf 828747000005984282) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684894357) (lf 1035947767908483077) (lf 12684894357) (lf 12684894357)) (node (lf 4765294659) (lf 9371981919621785370682) (lf 4765294659) (lf 4765294659)) (node (lf 13134568224772871192612) (lf 124809469624400) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424565) (lf 6936804524210208047140) (lf 3424565) (lf 3424565))) (node (node (lf 3288670247) (lf 1026922976333217838) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 9298194958719975735382) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 7674593210272011567118) (lf 1859755) (lf 1859755)) (node (lf 3473761) (lf 846777891189915704) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1044957171689521208) (lf 1597575)) (node (lf 483371) (lf 139646433083438) (lf 483371) (lf 483371)) (node (lf 114912724082885) (lf 9298185957018279116896) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 936853185627815950) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 819754097288069172) (lf 13758472331) (lf 13758472331)) (node (lf 11363446580124630417428) (lf 9371909858729212428340) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531274456344330260) (lf 1022420479572934678) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 7986798647) (lf 999887088273063958) (lf 7986798647) (lf 7986798647))) (node (node (lf 819738705199775878) (lf 1135009369739460666) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178115550791936065562) (lf 8855473083357955145782) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12839492374438441861196) (lf 124806381666352) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3227913) (lf 6936768493214165762080) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 1080989263955099748) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878649892996) (lf 8486484170782192386124) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 7231916387398939181068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 7969930279830390702118) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1044938474623041596) (lf 1105927)) (node (lf 11068532865974057336844) (lf 1035953265466703918) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 12322920481182758518798) (lf 1022398488668962828) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1974385) (lf 1044957168870948878) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 1008905281637974068) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 9371981916323250487348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1022435873004388378) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 846759199492243478) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 1035940073541779532) (lf 10805780631) (lf 10805780631)) (node (lf 8389107771) (lf 1008908577555464250) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323098144) (lf 138001058070584) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326231) (lf 7969840204539308245024) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414891845003001860) (lf 1135039056553410672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 9372026965513663807564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388489) (lf 7674512145478718750734) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457359) (lf 846773493143404592) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187975) (lf 3441023) (lf 999917877686108228) (lf 1187975)) (node (lf 11879645328) (lf 8855256909476329340980) (lf 11879645328) (lf 11879645328)) (node (lf 123709085556881) (lf 1022405085873045518) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 6789194534027151147028) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 963870384875814966) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 8265060179407863906358) (lf 105015642841239) (lf 105015642841239)) (node (lf 794713) (lf 1022408385884373028) (lf 794713) (lf 794713)) (node (lf 1139548161054703804) (lf 6051252716781923729434) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627467) (lf 138546787237895) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044470) (lf 9371927876426256826426) (lf 139650796044470) (lf 139650796044470)) (node (lf 827491) (lf 1022431477776384068) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 972865486616985632) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952419553286) (lf 963870381587218478) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 1135033558256894030) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 8559982882616152113166) (lf 811083) (lf 811083)) (node (lf 3391835) (lf 7969930285327948841008) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 9060335662) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 8265060178308352278580) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 1022399588717477908) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 972881983049498644) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1144014369836744758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466997) (lf 8855401025763917086774) (lf 466997) (lf 466997)) (node (lf 122610245066907) (lf 1022431475763118118) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980517089) (lf 972881983452151834) (lf 16980517089) (lf 16980517089))) (node (node (lf 103364831690900) (lf 1135026961791287386) (lf 103364831690900) (lf 103364831690900)) (node (lf 13624729795) (lf 963882476215320652) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 124809469689944) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 846766896073637924) (lf 3359031) (lf 3359031))) (node (node (lf 7046766629) (lf 1144016568389681198) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 8486511200076538052698) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 6789194530728616263694) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 936853188446388280) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286731) (lf 3539301) (lf 7969876246530466807864) (lf 286731)) (node (lf 11879653543) (lf 1026932871938015278) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 8855464095949909688410) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 999895883829346318) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 126450682675205) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 963869282075787316) (lf 1482805) (lf 1482805)) (node (lf 5973368901) (lf 1022413882368851988) (lf 5973368901) (lf 5973368901)) (node (lf 16443547829) (lf 122055723548692) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 981886982408585274) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 8855419040162426601526) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 846773493613166640) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16913400032) (lf 122056126201882) (lf 16913400032) (lf 16913400032))) (node (node (lf 2214813711) (lf 1026943869403299936) (lf 2214813711) (lf 2214813711)) (node (lf 6778560579) (lf 1135019264605536332) (lf 6778560579) (lf 6778560579)) (node (lf 1892455) (lf 138004279394396) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 999917875538624548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1044939579771912252) (lf 1597587)) (node (lf 12550758539) (lf 1144031961552699438) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 8855473108646722584676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211023) (lf 882783598464761870) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 98964972617780) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447589) (lf 9298140896832749518900) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 124804636835862) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 855780696290361366) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 112159246368844) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 9372080996614564446262) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373654) (lf 1022420481854636088) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195149) (lf 999895885037305888) (lf 3195149) (lf 3195149))) (node (node (lf 3422871587) (lf 1080990361923141637) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 8855446073854818779212) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584161895) (lf 8560081960708442816524) (lf 7584161895) (lf 7584161895)) (node (lf 3342661) (lf 7231952435987167510576) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 3219847) (lf 122059079794758) (lf 1171591)) (node (lf 91277957880799342247591950) (lf 1135033558256893998) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523155985) (lf 1022418279878557708) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312604388730732592) (lf 7674539170375017906196) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436088337) (lf 1080962875541815348) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 837769591484006454) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1022413883174158368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 122058542596118) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 1144026463994478599) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 1144016568389845050) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 1022425979681292348) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 972881983854805024) (lf 3227941) (lf 3227941))) (node (node (lf 810740302977712260) (lf 837768490630152238) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 1008926169741606990) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 6789077437138304417806) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342673) (lf 936853187909517360) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 126452897726469) (lf 122059078991942) (lf 1253509)) (node (lf 1466419) (lf 7896044232040197341236) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 1022413881966198798) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13651140118577370775602) (lf 999895884231999508) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812127763) (lf 1026920779524898870) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 9371864823832450269238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 1022431475628900388) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 210015244730478) (lf 6789194537325686030362) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10805797013) (lf 1008923973335646294) (lf 10805797013) (lf 10805797013)) (node (lf 4094042145) (lf 9371954898024021098554) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 1022431477910601798) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 1044957170078908448) (lf 3457327) (lf 3457327))) (node (node (lf 819747502366670982) (lf 1135007169977434158) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638143177) (lf 9298140915524447191126) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 7969714093854136991758) (lf 1941731) (lf 1941731)) (node (lf 3195229) (lf 122057602596912) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 999907981276004408) (lf 1138821)) (node (lf 12416524453) (lf 1144026463994478638) (lf 12416524453) (lf 12416524453)) (node (lf 59929625501773) (lf 9298194960918998990938) (lf 59929625501773) (lf 59929625501773)) (node (lf 1024109) (lf 828740402936217614) (lf 1024109) (lf 1024109))) (node (node (lf 10403045515) (lf 138547391594542) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 1080962874132250676) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241853509) (lf 1022425976996937748) (lf 6241853509) (lf 6241853509)) (node (lf 974951) (lf 693636812161368086) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 1035930175722176517) (lf 5838675991) (lf 5838675991)) (node (lf 101717040758936) (lf 8855446061760190873654) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725987057755) (lf 104465416609840) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 738678305993293856) (lf 3416479) (lf 3416479))) (node (node (lf 157232310468622) (lf 1080987064931844192) (lf 157232310468622) (lf 157232310468622)) (node (lf 112713432342723) (lf 8412679180088710447180) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563297027211302) (lf 6051252709085342334988) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 999895885439959078) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3391859) (lf 999907981544439868) (lf 172037)) (node (lf 4094042125) (lf 1080983764853276718) (lf 4094042125) (lf 4094042125)) (node (lf 1062962225558880396) (lf 9372026978707803340900) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 7969930266636251168782) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174434898054) (lf 963869282075574279) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 1022407285701640218) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986815033) (lf 855785094336938006) (lf 7986815033) (lf 7986815033))) (node (node (lf 2214797333) (lf 1008918473160097797) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 8265060181606887161914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943790294) (lf 1022424879901212728) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178773) (lf 7305739403486046912544) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 1135033558861054054) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8855464088253328293964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161865) (lf 855787292689137676) (lf 7584161865) (lf 7584161865)) (node (lf 3342663) (lf 999900284157624368) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 3441021) (lf 118760007237720) (lf 204817)) (node (lf 1450033) (lf 6863008549512073887796) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1022431474018287628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177905) (lf 7674566191972782178324) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456911) (lf 1144013270325116980) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091751) (lf 8412553067204515938358) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 1022424878290599968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065690716) (lf 891795195766030358) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 7969822190145161576596) (lf 123154228576334) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 9298122885732774887482) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321377) (lf 1044959920737026108) (lf 15101321377) (lf 15101321377)) (node (lf 3211559) (lf 882793494069411872) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682362613892) (lf 981883680853491758) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 1135026961187029070) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 675618015605342222) (lf 893027) (lf 893027)) (node (lf 3473749) (lf 1044939578966605872) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384593) (lf 98965106622510) (lf 122059750080592) (lf 1384593)) (node (lf 3959840803) (lf 8486340042399976734772) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609772716176) (lf 1022425976594284558) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007251) (lf 828743701471100948) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1080963973643681797) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1080963973643878454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 1022413883576811558) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114718431) (lf 792718202986954778) (lf 17114718431) (lf 17114718431))) (node (node (lf 12684845205) (lf 1135024762902249558) (lf 12684845205) (lf 12684845205)) (node (lf 175925887369248) (lf 9371972912422530613306) (lf 175925887369248) (lf 175925887369248)) (node (lf 13134568226422340206660) (lf 1044959921408114758) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309875) (lf 7231916400593078714404) (lf 3309875) (lf 3309875))) (node (node (lf 1035927981061849222) (lf 963872580610506798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214723) (lf 9371954913417183887446) (lf 5302214723) (lf 5302214723)) (node (lf 1958091) (lf 6789149494732342476814) (lf 1958091) (lf 1958091)) (node (lf 3375457) (lf 7231970454783723536440) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 999917876880801848) (lf 1138823)) (node (lf 15637881001) (lf 126450682937390) (lf 15637881001) (lf 15637881001)) (node (lf 59929625468941) (lf 9372081016405773746266) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177933) (lf 7674692289463813898254) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 139646432821255) (lf 13624369291) (lf 13624369291)) (node (lf 93089501971846011145191444) (lf 8265105214304626065460) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531274456747098180) (lf 1044959918052671508) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 8523800663) (lf 7305631311597431685142) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834835) (lf 1135009369000722437) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104750433446281258) (lf 8855464076158700388406) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389402717) (lf 1022431476434206768) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707))) (node (node (lf 270353) (lf 1035953265466703877) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 9371909871923351961676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 999889286625263628) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440961) (lf 7969822193439333613606) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1220741) (lf 3375481) (lf 972880879779774524) (lf 1220741)) (node (lf 11068532859376584917004) (lf 1080987063388209198) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 61028197523471) (lf 9372081023002843512934) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194343) (lf 999917874062229518) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 981883683873701940) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 9371972909123995729972) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 124807321698330) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716105719864) (lf 855787293360226326) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 5972959257) (lf 1026932871938015237) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 9298077849736501100602) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 972878682836893752) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162391) (lf 999900283083882528) (lf 3162391) (lf 3162391))) (node (node (lf 6778298403) (lf 1144040758115811430) (lf 6778298403) (lf 6778298403)) (node (lf 963880284776317062) (lf 9298194953222417596492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659625) (lf 122055186677772) (lf 128108608659625) (lf 128108608659625)) (node (lf 3490125) (lf 7305757426680649449520) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598057) (lf 3359103) (lf 127558248546408) (lf 598057)) (node (lf 401425) (lf 8043600170231632674868) (lf 401425) (lf 401425)) (node (lf 123709085556937) (lf 1044959917515800588) (lf 123709085556937) (lf 123709085556937)) (node (lf 16174948529) (lf 855774099086278676) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940557) (lf 918834388602028086) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 9371783759039157452854) (lf 135802102669479) (lf 135802102669479)) (node (lf 729175) (lf 124805307924512) (lf 729175) (lf 729175)) (node (lf 14020088513050138345532) (lf 999917874599100438) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107389979) (lf 131950321729614) (lf 6107389979) (lf 6107389979)) (node (lf 140200551866551) (lf 8486484160886587736122) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101206689) (lf 15235268700) (lf 15101206689) (lf 15101206689)) (node (lf 3375405) (lf 999907979665391648) (lf 3375405) (lf 3375405))) (node (node (lf 56628540203047) (lf 1135006070465789998) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 1080989262411497550) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 7674539167076483022862) (lf 909411) (lf 909411)) (node (lf 3424599) (lf 999906881227489328) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646761) (lf 102258474074119) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 918833285265195060) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 124804099964942) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 846758099980615700) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1135007169977434117) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 8265105215404137693238) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191309338) (lf 124807321796646) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17114833137) (lf 999900282681229338) (lf 17114833137) (lf 17114833137))) (node (node (lf 12684894349) (lf 1035947770123173978) (lf 12684894349) (lf 12684894349)) (node (lf 13356277955) (lf 9298239979323086733370) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 1044959922079203408) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473717) (lf 855785095276462116) (lf 3473717) (lf 3473717))) (node (node (lf 3825541159) (lf 1035930175722176558) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 9298239994716249522262) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 7969741115451901263886) (lf 2056395) (lf 2056395)) (node (lf 3490145) (lf 999902483717783608) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 936853188714823740) (lf 1204363)) (node (lf 3154468899) (lf 981902372551442478) (lf 3154468899) (lf 3154468899)) (node (lf 114912724082829) (lf 9371972933313251541088) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 972881982646845454) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13758505101) (lf 837768495663366196) (lf 13758505101) (lf 13758505101)) (node (lf 11363464594523139899412) (lf 8265123228703135580212) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531274456746983444) (lf 1022424877619511318) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 7986667575) (lf 6789149499130388987926) (lf 7986667575) (lf 7986667575))) (node (node (lf 963853893275631750) (lf 1144016568389681157) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104749883086422042) (lf 9298194941127789690934) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195735) (lf 122057602654256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 855780696961450016) (lf 3260681) (lf 3260681))) (node (node (lf 123156108083344) (lf 1135032459349426276) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 8855419052257054507084) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7674638245168773726220) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 999913477626265638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3473785) (lf 972885284402954308) (lf 122887)) (node (lf 26941189316623) (lf 1080989262411497518) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 1022399588180606988) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129454063665) (lf 6493929535256949604372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 9298239976024551850036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 124804905271322) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 999902481436082198) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1080976069815566412) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 1026922976333381690) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323032608) (lf 1044959920468590648) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359007) (lf 846764697050382368) (lf 3359007) (lf 3359007))) (node (node (lf 99517145063587) (lf 1144046255808168048) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 666610816350584846) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490127) (lf 999902483180912688) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253511) (lf 3473791) (lf 122058944774212) (lf 1253511)) (node (lf 16107577512) (lf 9297978767246163886132) (lf 16107577512) (lf 16107577512)) (node (lf 132505178579089) (lf 1022407284896333838) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 6936768486617095995412) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 981884780365135877) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8412634131997808754742) (lf 105015642742935) (lf 105015642742935)) (node (lf 729161) (lf 1022413883442593828) (lf 729161) (lf 729161)) (node (lf 2089087) (lf 6493974574551758274586) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 138547525812302) (lf 14698111115) (lf 14698111115)) (node (lf 17047216314) (lf 8412724206189379584058) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 1022435875822960708) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 999917875270189088) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120685952352403462) (lf 981884780365135918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 1135039055815114830) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 6493974567954688507918) (lf 811051) (lf 811051)) (node (lf 3440987) (lf 936845485690978352) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1812045835) (lf 119855827861550) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 8412634130898297126964) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1022401787740766228) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 104463537504276) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1144014369970962486) (lf 1220629) (lf 1220629)) (node (lf 466985) (lf 9298122883533751631926) (lf 466985) (lf 466985)) (node (lf 122610245001371) (lf 1022435873809694758) (lf 122610245001371) (lf 122610245001371)) (node (lf 17047716080) (lf 122058542628890) (lf 17047716080) (lf 17047716080))) (node (node (lf 103364831690892) (lf 1135026961187028999) (lf 103364831690892) (lf 103364831690892)) (node (lf 14161600707) (lf 1008918473160114252) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1044959922616074328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 999902482375606308) (lf 3408183) (lf 3408183))) (node (node (lf 3825606697) (lf 112155421147182) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 8855446081551400173658) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 6936768483318561112078) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 972881985465417784) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 882806688208945208) (lf 286739)) (node (lf 12416524455) (lf 1035940071326973998) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 9298185953719744233562) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 6936804512115580141582) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 126452763508782) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286643) (lf 981883680853704756) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973368853) (lf 1022418280415428628) (lf 5973368853) (lf 5973368853)) (node (lf 138554908639412) (lf 6493947550754970746902) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12147957909) (lf 1008908580038639674) (lf 12147957909) (lf 12147957909)) (node (lf 101717040857256) (lf 9298140897932261146678) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956382669815962) (lf 1022420481317765168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 1044919782925369370) (lf 3162371) (lf 3162371))) (node (node (lf 2214780943) (lf 1035951066443415557) (lf 2214780943) (lf 2214780943)) (node (lf 6778593349) (lf 1144026463994495052) (lf 6778593349) (lf 6778593349)) (node (lf 57731273252903) (lf 127558584352872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 122056797290532) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3506545) (lf 7969876248729490063420) (lf 1597603)) (node (lf 102266058326154) (lf 1008926169741606958) (lf 102266058326154) (lf 102266058326154)) (node (lf 936861435992506508) (lf 9298194966416557129828) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 999906878945787918) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 98961281417223) (lf 3154239499) (lf 3154239499)) (node (lf 103916265447573) (lf 9371927873127721943092) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 124809469149206) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781943) (lf 7969786155846221561878) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 963882479369502796) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 918836583800078394) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479638) (lf 846777893270290488) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 8560081971703559094304) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1080990363332509798) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 9298167931624653324364) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274569) (lf 6936804511016068513804) (lf 7047274569) (lf 7047274569)) (node (lf 3162439) (lf 7674674293757002055728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3375485) (lf 972891881472720976) (lf 1237127)) (node (lf 11142328842871013457934) (lf 1135039055815114798) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 62128917192783) (lf 1022420478901846028) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 6493974571253223391252) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436219409) (lf 1080962875676033076) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968695334) (lf 7896044233139708969014) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8191327264458147414166) (lf 1022418281220735008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056411) (lf 7674728322658879438870) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 1144026464598868044) (lf 12416458905) (lf 12416458905)) (node (lf 1024061) (lf 8265105217603160948794) (lf 1024061) (lf 1024061)) (node (lf 123710025179297) (lf 1022435875286089788) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260709) (lf 104464342810656) (lf 3260709) (lf 3260709))) (node (node (lf 1026913085091496068) (lf 918833285130780718) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1026940568519524430) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 855766402102116366) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375445) (lf 972881984928546864) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384581) (lf 131950455947269) (lf 1044943972181180486) (lf 1384581)) (node (lf 3691421747) (lf 8043618184630142189620) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 1022418280012775438) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023669) (lf 855785094202720276) (lf 2023669) (lf 2023669))) (node (node (lf 3422773267) (lf 1026920779659116598) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 981884780365332534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 1022435873675477028) (lf 123159866687640) (lf 123159866687640)) (node (lf 1720444884832141422) (lf 6936768489915630878746) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805797005) (lf 1026938371845161046) (lf 10805797005) (lf 10805797005)) (node (lf 3825606689) (lf 8486529196882861523002) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 1022435875957178438) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 6789194542823244169252) (lf 3522863) (lf 3522863))) (node (node (lf 1035920284480454790) (lf 1144014369366392878) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 720654011879129102) (lf 1941707) (lf 1941707)) (node (lf 3277149) (lf 1044931877553274928) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 936849883737489464) (lf 1204357)) (node (lf 15637749925) (lf 119852807864366) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 9371981937213971415130) (lf 51132727140365) (lf 51132727140365)) (node (lf 893005) (lf 999900281875922958) (lf 893005) (lf 893005))) (node (node (lf 11476787339) (lf 138547525812270) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1135006070466002996) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853461) (lf 1022431474555158548) (lf 6241853461) (lf 6241853461)) (node (lf 974935) (lf 999883789738131478) (lf 974935) (lf 974935))) (node (node (lf 5838659603) (lf 1035930175722176519) (lf 5838659603) (lf 5838659603)) (node (lf 101716906541208) (lf 9298167919530025418806) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241869901) (lf 124807321878576) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 6789149504627947126816) (lf 3482023) (lf 3482023))) (node (node (lf 157232310435854) (lf 1135030260326170720) (lf 157232310435854) (lf 157232310435854)) (node (lf 125907840311491) (lf 8486466156383682871372) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 7674566187574735667212) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3424627) (lf 7969930291925018607676) (lf 303109)) (node (lf 4093943821) (lf 1135026961187029038) (lf 4093943821) (lf 4093943821)) (node (lf 1062963875027648652) (lf 9372081021903331885156) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735119) (lf 936826793993306126) (lf 8523735119) (lf 8523735119))) (node (node (lf 9664848006) (lf 963869285364187188) (lf 9664848006) (lf 9664848006)) (node (lf 134702591025301) (lf 9371954894725486215220) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 792718203456716826) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986683961) (lf 7305739397988488773654) (lf 7986683961) (lf 7986683961))) (node (node (lf 3825410069) (lf 1008918475643289676) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 8412634134196832010298) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1022431476971077688) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 7674674284960909033504) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 1135033558256893959) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 9298185946023162839116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584161833) (lf 999902480764993548) (lf 7584161833) (lf 7584161833)) (node (lf 3375437) (lf 8560118009296671146032) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335889) (lf 3473789) (lf 122060287754328) (lf 335889)) (node (lf 401455) (lf 7527091336166825705524) (lf 401455) (lf 401455)) (node (lf 101553901283135817486237712) (lf 1022435872064864268) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175145169) (lf 720657310414012436) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940559) (lf 1144013270459334708) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 8486340043499488362550) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1022425977802244128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065690684) (lf 999907978994302998) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269787) (lf 123154362794062) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 9371909862027747311674) (lf 16980091067) (lf 16980091067)) (node (lf 15101272273) (lf 124807724646468) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 999906880153747488) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 1008905279020367918) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1144034160575987790) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 999881590177972238) (lf 1007725) (lf 1007725)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646737) (lf 100064484048942) (lf 1044957173300133968) (lf 1646737)) (node (lf 3959840787) (lf 8855274923874838855732) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 936826794463068174) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 855787293226008596) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1080963975053443126) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1135007169977630774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1022418281623388198) (lf 1794139) (lf 1794139)) (node (lf 17114718399) (lf 999895884634652698) (lf 17114718399) (lf 17114718399))) (node (node (lf 12684845197) (lf 1144031962157006934) (lf 12684845197) (lf 12684845197)) (node (lf 175925618933792) (lf 8855473085556978401338) (lf 175925618933792) (lf 175925618933792)) (node (lf 13134568226422340206628) (lf 1022435876628267088) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3375413) (lf 792723700545093668) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 981886979388424238) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 8486529212276024311894) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 855775198195269646) (lf 1958059) (lf 1958059)) (node (lf 3408225) (lf 7674692312553558081592) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 122058139467832) (lf 1204359)) (node (lf 1400875) (lf 131948912164910) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8486529217773582450784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 846754801445732366) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 139647037456430) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782372) (lf 8855401024664405458996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1531274456747098132) (lf 1022401787874983958) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 8523800631) (lf 7674566193072293806102) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 1135009369605242938) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104750433446281242) (lf 9298185933928534933558) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057741) (lf 1022435874480783408) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178761) (lf 999890387479085088) (lf 3178761) (lf 3178761))) (node (node (lf 794657) (lf 1035953267681312868) (lf 794657) (lf 794657)) (node (lf 1026930679425286276) (lf 8265123241897275113548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 6936768482219049484300) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473729) (lf 828753597075750950) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1351813) (lf 3408249) (lf 999917877149237308) (lf 1351813)) (node (lf 11068532865974057385996) (lf 1135030259721961518) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12322920481182758551622) (lf 124805308178464) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114734831) (lf 122055320895502) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 1008905279020367877) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 8855473082258443518004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 1022424877887946778) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716105588792) (lf 7231970436092025864214) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 5973155865) (lf 1026932871938015239) (lf 5973155865) (lf 5973155865)) (node (lf 4094124085) (lf 9371864826031473524794) (lf 4094124085) (lf 4094124085)) (node (lf 53332287299617) (lf 101161714286648) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 855787294031314976) (lf 3211543) (lf 3211543))) (node (node (lf 3557105701) (lf 1144040758250029158) (lf 3557105701) (lf 3557105701)) (node (lf 1035937878814244998) (lf 9371981929517390020684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 5903624714399380570126) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359055) (lf 7674692308155511570480) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 999907982081310788) (lf 79791760605869320014184452)) (node (lf 925745) (lf 8264961099116549947444) (lf 925745) (lf 925745)) (node (lf 132505178579145) (lf 1022398488803180558) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 738671708923527188) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879587985) (lf 100064618463286) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 7896125297933001785398) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 124809469231136) (lf 5973401625) (lf 5973401625)) (node (lf 16980549821) (lf 122055857766422) (lf 16980549821) (lf 16980549821))) (node (node (lf 12550627475) (lf 131950455947342) (lf 12550627475) (lf 12550627475)) (node (lf 12819316918) (lf 8855419042361449857082) (lf 12819316918) (lf 12819316918)) (node (lf 1013431976446263456) (lf 127558584090728) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 936836689597956128) (lf 3391789) (lf 3391789))) (node (node (lf 88858040197222780681601030) (lf 1144013269854748718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1135032458745249870) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 693632414114856974) (lf 909387) (lf 909387)) (node (lf 3473751) (lf 999907980739133488) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7379454317793767374980) (lf 112159246352430) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 7896125296833490157620) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 124809469083662) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 999902481301864468) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1135007170581987382) (lf 12013756563) (lf 12013756563)) (node (lf 466999) (lf 8412679167994082541622) (lf 466999) (lf 466999)) (node (lf 104576584816600607743361050) (lf 1022424878693253158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114833121) (lf 846761398515499034) (lf 17114833121) (lf 17114833121))) (node (node (lf 12684796045) (lf 1080983766396960858) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 9372026955618059157562) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 124809066020952) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506485) (lf 828752497564123172) (lf 3506485) (lf 3506485))) (node (node (lf 7046766631) (lf 1080966172666970158) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 9372081014206750490710) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 747675609643401230) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 8560136028093227171896) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 972881985733853244) (lf 1335435)) (node (lf 3959808043) (lf 1008923970718318638) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 8855473106447699329120) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 104463134851086) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 837768495797583924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363464596172608667668) (lf 8412697181293080428596) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1761367) (lf 1022425977131155478) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7674593214670058078230) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198214) (lf 1144016568860000314) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105016045559979) (lf 9371981917422762115126) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862875) (lf 124809469362224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1135032459483644004) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 9298140910026889052236) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 7969786150348663422988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 999917875672842278) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3506553) (lf 107764890959940) (lf 188423)) (node (lf 61026184060943) (lf 1135032458745249838) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1022405085738827788) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 855766402504769556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 1035926877187244037) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 9372026952319524274228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1044959918455324698) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 936853186164686870) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 1135019265209892940) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 1035930175722340410) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401054597152) (lf 104466221916220) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408159) (lf 999902482107170848) (lf 3408159) (lf 3408159))) (node (node (lf 125905424130211) (lf 1144052852743716988) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528773) (lf 1008923970718318670) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 999880490666328078) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211601) (lf 8560136023695180660784) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384583) (lf 3506559) (lf 999913479773749318) (lf 1384583)) (node (lf 16107577488) (lf 9371765743541136310324) (lf 16107577488) (lf 16107577488)) (node (lf 132506252353737) (lf 1022408384407977998) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 855780696156143636) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 981884780365135879) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 8486421108292781178934) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1022418281489170468) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884832141422) (lf 855771900465643546) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14698373275) (lf 139647037456462) (lf 14698373275) (lf 14698373275)) (node (lf 17047216310) (lf 8486511182484352008250) (lf 17047216310) (lf 17047216310)) (node (lf 811075) (lf 124807723843652) (lf 811075) (lf 811075)) (node (lf 3359023) (lf 8560262115688654241824) (lf 3359023) (lf 3359023))) (node (node (lf 127004935774371) (lf 1008906378532012078) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012101) (lf 1144052852273938510) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 6789122473134578204686) (lf 614443) (lf 614443)) (node (lf 3473755) (lf 999913478297354288) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033271307) (lf 123154228576302) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 8486421107193269551156) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1022405086275698708) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 122058542579732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3556941843) (lf 918836587625283642) (lf 3556941843) (lf 3556941843)) (node (lf 466969) (lf 8265123229802647207990) (lf 466969) (lf 466969)) (node (lf 1126021967331868874) (lf 124805710577702) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17047716064) (lf 999913476820959258) (lf 17047716064) (lf 17047716064))) (node (node (lf 103364428988556) (lf 1135026961925505114) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161633475) (lf 1026932871938031692) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 14898978908) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 972881984123240484) (lf 3424567) (lf 3424567))) (node (node (lf 7046832169) (lf 963882476215304238) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 9298167939321234718810) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 855780695753490446) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 104465953423416) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548899) (lf 3424615) (lf 7674737348549831868472) (lf 548899)) (node (lf 15637749927) (lf 1080976068271767598) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 9371972930014716657754) (lf 51132727140421) (lf 51132727140421)) (node (lf 893029) (lf 855785093800067086) (lf 893029) (lf 893029))) (node (node (lf 11476770955) (lf 131950321729582) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 1008905279020580916) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241804357) (lf 1022420479438716948) (lf 6241804357) (lf 6241804357)) (node (lf 2023543) (lf 855768601662275606) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 1008908580172857402) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 9371927874227233570870) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321755) (lf 846773495223779376) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 6936714450018637217824) (lf 3195139) (lf 3195139))) (node (node (lf 1812127759) (lf 1035951068658057312) (lf 1812127759) (lf 1812127759)) (node (lf 6778626117) (lf 8043744298613848326220) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 6789194543922755797030) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 882808887232200764) (lf 7158066364012550996100)) (node (lf 4094042149) (lf 1026940568519524398) (lf 4094042149) (lf 4094042149)) (node (lf 8707800064226900869260) (lf 9371981942711529554020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 7674737325460087685134) (lf 8523735143) (lf 8523735143))) (node (node (lf 5301985295) (lf 98965106835508) (lf 5301985295) (lf 5301985295)) (node (lf 134702859493557) (lf 8412724202890844700724) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713788950) (lf 1044959918186889238) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577650871) (lf 792716003963699222) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 963882479503720524) (lf 3825410071) (lf 3825410071)) (node (lf 102816351084699) (lf 7896125300132025040954) (lf 102816351084699) (lf 102816351084699)) (node (lf 139653010940122) (lf 104465953480760) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260685) (lf 6936804522011184791584) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9371954907919625748556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274537) (lf 855785093665849356) (lf 7047274537) (lf 7047274537)) (node (lf 3211591) (lf 7969822198936891752496) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3391869) (lf 114361960726608) (lf 1368199)) (node (lf 11142328842871013425166) (lf 1144046255204073518) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62128917192781) (lf 124807321583628) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 855771900062990356) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731956877) (lf 1135006071070359604) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245968695318) (lf 8043618185729653817398) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061571222) (lf 1022420480244023328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 882787996511272982) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 117656804573262) (lf 14563942553) (lf 14563942553)) (node (lf 8389107765) (lf 8486466146488078221370) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 124807186972732) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 122058542678048) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 98961281417262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1035947767908483150) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 7305586271203111387150) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3391829) (lf 104465416552496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646725) (lf 138547525812229) (lf 1044957172629045318) (lf 1646725)) (node (lf 3959857203) (lf 8264979113515059462196) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898653840) (lf 124807321600014) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056437) (lf 7231952420594004721684) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1035927976698888197) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1008906378532208694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 124805576359972) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783967) (lf 855780696558796826) (lf 17114783967) (lf 17114783967))) (node (node (lf 12684894363) (lf 1035945571099918422) (lf 12684894363) (lf 12684894363)) (node (lf 175925887434800) (lf 8855464078357723643962) (lf 175925887434800) (lf 175925887434800)) (node (lf 1876069) (lf 124807858061382) (lf 1876069) (lf 1876069)) (node (lf 3195187) (lf 6936768495413189017636) (lf 3195187) (lf 3195187))) (node (node (lf 8486322021408760414342) (lf 918836583665713198) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 8855446079352376918102) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 999887087736193038) (lf 1941675) (lf 1941675)) (node (lf 3293533) (lf 1044957171152650288) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 999913478834225208) (lf 1335429)) (node (lf 12416589993) (lf 123151745400878) (lf 12416589993) (lf 12416589993)) (node (lf 59929625468997) (lf 9298239996915272777818) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177957) (lf 855787292823355406) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 139646432821253) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 1144013269854961716) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 1022435872601735188) (lf 5973254165) (lf 5973254165)) (node (lf 974903) (lf 6051252714582900473878) (lf 974903) (lf 974903))) (node (node (lf 5838921751) (lf 1080966174076698682) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9371954895824997842998) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1022424879364341808) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 855775199403229216) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1135030260460388448) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8855401037858544992332) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 999887087601975308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 855785095410679846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3539315) (lf 936852082760745020) (lf 565253)) (node (lf 11068316686594471133196) (lf 1144034160575987758) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 44535523139599) (lf 9298240003512342544486) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 999913476015652878) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597698182) (lf 981883680853491717) (lf 9597698182) (lf 9597698182)) (node (lf 103915996881045) (lf 8486529193584326639668) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1022413882771505178) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 7674674279463350894614) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972893717) (lf 1008918473160097799) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 8486421110491804434490) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800657) (lf 972878681226281016) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227925) (lf 7969822190140798730272) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 1135033558995271782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 9371972922318135263308) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 999906878811570188) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440973) (lf 855787295105056816) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598033) (lf 3506557) (lf 14899724380) (lf 598033)) (node (lf 7583703087) (lf 819754093462863924) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298454544) (lf 124803965747212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175145137) (lf 999887088138846228) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715085) (lf 837769595174993974) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 8855274924974350483510) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 1711436586065559612) (lf 936831192039817238) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 6107127827) (lf 125353386082382) (lf 6107127827) (lf 6107127827)) (node (lf 16980091061) (lf 8265123232001670463546) (lf 16980091061) (lf 16980091061)) (node (lf 123709622460577) (lf 124808529952848) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 7969885240535582031904) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 1026919677798285358) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 1026943867054456910) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 6493947546356924235790) (lf 893003) (lf 893003)) (node (lf 3539285) (lf 7969876242132420296752) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384601) (lf 100064618266670) (lf 122060286951512) (lf 1384601)) (node (lf 92484965266054652776169490) (lf 9297996781644673400884) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 712787) (lf 1022431474152505358) (lf 712787) (lf 712787)) (node (lf 2023651) (lf 7231970434992514236436) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1080963973643681799) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1144014369366589494) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 828753599156125734) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114587327) (lf 855785094605373466) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805747853) (lf 1008926172358901850) (lf 10805747853) (lf 10805747853)) (node (lf 1441184869865881632) (lf 9298194943326812946490) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 13134550210374361710628) (lf 124808529150032) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391797) (lf 8560081973902582349860) (lf 3391797) (lf 3391797))) (node (node (lf 2751782949) (lf 1008908577555300398) (lf 2751782949) (lf 2751782949)) (node (lf 5302214667) (lf 9298185951520720978006) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 7231871352502177021966) (lf 1859787) (lf 1859787)) (node (lf 3440993) (lf 7969840217733447778360) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1044936275599786040) (lf 1335431)) (node (lf 385067) (lf 138546787237934) (lf 385067) (lf 385067)) (node (lf 100344827939107644646129676) (lf 8855464099248444571744) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 999902480899211278) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 819754097153851444) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363464596172608782356) (lf 9298122882434240004148) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1531272257321074708) (lf 1022405086409916438) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 7986798679) (lf 720658409925640214) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 1135009369000722439) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104750433446215706) (lf 9371972910223507357750) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8389369933) (lf 96763667775536) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 6789194540624220913696) (lf 3211529) (lf 3211529))) (node (node (lf 15100813465) (lf 1080989263820882020) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878448541828) (lf 8412697194487219961932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 855780695619272716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506497) (lf 104464745463846) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1613957) (lf 3424633) (lf 122058407903292) (lf 1613957)) (node (lf 11068532865973654683660) (lf 1144037459110920238) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 12322920481182758551566) (lf 1022395190134030348) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718439) (lf 1044913185855602702) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 1008905279020367879) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 9298194940028278063156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1022431474957811738) (lf 122610110881943) (lf 122610110881943)) (node (lf 206715166064696) (lf 7674692293861860409366) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10268893333) (lf 1035940071326973957) (lf 10268893333) (lf 10268893333)) (node (lf 499771) (lf 981886979388588090) (lf 499771) (lf 499771)) (node (lf 1585320401323098192) (lf 124806918537272) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 7674692299359418548256) (lf 3277079) (lf 3277079))) (node (node (lf 6778429477) (lf 1135039056419192944) (lf 6778429477) (lf 6778429477)) (node (lf 8486466154191170060422) (lf 9298239989218691383372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 855765302590472206) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408207) (lf 7969840213335401267248) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1106053) (lf 3408255) (lf 999913479639531588) (lf 1106053)) (node (lf 7583703057) (lf 8412535051706494795828) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353741) (lf 1022399588314824718) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 747678908178284564) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 963870384741597238) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 8043699250522946633782) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288983) (lf 1044959918857977888) (lf 6510288983) (lf 6510288983)) (node (lf 16980484285) (lf 1044957169407819798) (lf 16980484285) (lf 16980484285))) (node (node (lf 14698111123) (lf 138547391594574) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044470) (lf 9298140900131284402234) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859683) (lf 1022425980218163268) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 999913477223612448) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120682653817520134) (lf 837769590141796398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 1144039658134208590) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 999883789201260558) (lf 909355) (lf 909355)) (node (lf 3359067) (lf 8560181059691454447664) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 8926117934) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 8043699249423435006004) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 882809990501924884) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1135007170716205110) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 8486466144289054965814) (lf 3825639449) (lf 3825639449)) (node (lf 12765696388194831515674) (lf 1022425978204897318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114734817) (lf 936853186433122330) (lf 17114734817) (lf 17114734817))) (node (node (lf 87971266199692) (lf 1135026961187028997) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 9372080998813587701818) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 138003205554264) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 855787294299750436) (lf 3522869) (lf 3522869))) (node (node (lf 3825541157) (lf 1135009369000722478) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 8412724223781565628506) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 999890386271125518) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539297) (lf 891817192172601400) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 104466221858876) (lf 1597579)) (node (lf 3154468875) (lf 1080981565829988398) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 9298194964217533874272) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 122058542530574) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 918833288956182580) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 8486484157588052852788) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 1022431474689376278) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783959) (lf 6789194535126662774806) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 1144016568389681159) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559963) (lf 9298239977124063477814) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 1044959919931719728) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 7969786161343779700768) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 9371927886321861476428) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 792710506405560332) (lf 7047274597) (lf 7047274597)) (node (lf 3227973) (lf 6936804530807277813808) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3539321) (lf 122058945577028) (lf 319495)) (node (lf 11142049619144025096206) (lf 1144039658134208558) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 53331750412365) (lf 1022407284762116108) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 7674521155976508391444) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 1035926879402246196) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 9372080995515052818484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631447) (lf 1022407286104293408) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007675) (lf 972881983183716374) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 1135019265344110668) (lf 10805780629) (lf 10805780629)) (node (lf 8389107771) (lf 1080966172667134010) (lf 8389107771) (lf 8389107771)) (node (lf 12986944727638820388896) (lf 124807321976892) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490079) (lf 891817190561988640) (lf 3490079) (lf 3490079))) (node (node (lf 125906229436579) (lf 1144052852877934716) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 1080981565829988430) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 5903633721598635327502) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244369) (lf 882809992380973104) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 3539327) (lf 972886377337913414) (lf 1646727)) (node (lf 131953274978448) (lf 7527109350565335220276) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353681) (lf 1130494775464869902) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 7231916391796985692180) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 981884783385329718) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 8855355989767643299894) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509721) (lf 1022420480512458788) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884832141422) (lf 720660608948895770) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 120409073868939) (lf 981902375571374166) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094107697) (lf 8855446063959214129210) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 124809469526084) (lf 1876195) (lf 1876195)) (node (lf 3408175) (lf 122056528855072) (lf 3408175) (lf 3408175))) (node (node (lf 127005875314855) (lf 1026920777309929518) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564335817) (lf 8265123247394833252438) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 855771899660337166) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490139) (lf 972874282710007856) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812062219) (lf 123154362794030) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 8855355988668131672116) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 1022407285298987028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 999907978860085268) (lf 16980549861) (lf 16980549861))) (node (node (lf 3556974613) (lf 102263641718842) (lf 3556974613) (lf 3556974613)) (node (lf 101717107974313) (lf 8412697182392592056374) (lf 101717107974313) (lf 101717107974313)) (node (lf 1126021967331868826) (lf 1044959919260631078) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139654890127584) (lf 972862188082102298) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 103364831641740) (lf 1144034161180262490) (lf 103364831641740) (lf 103364831641740)) (node (lf 8338874188302428700867) (lf 1035940071326990412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 15235530844) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 104464611246116) (lf 3473719) (lf 3473719))) (node (node (lf 7046897705) (lf 981896874993221678) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140427) (lf 9371954915616207143002) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194637) (lf 7674638246268285353998) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 122058542874680) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p33988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472e84183688d9f1ae4367509d843a4272880c1cd04960902429c6cd2202214a3dcc8230f7147260ca8368a38f21448e2d0a706cd12be257867c8eaf06dc3ab51c384ce0a528e0c27306920af28dfc2950fff1ffc4118772a37b086419b91108eaf1564303824d042e0d042b682310ffa20e43ab51bb84ca0bc416247998f32177c3cd8816a37343fc3c350c7a18e198a3aec8550eb946de0f78cfea34b469402a51b580c2019412c51b38c66164a8d8d0c30f1d42de28890b6a35f208c3ff51ad8d861b1c1ad471990621c6402a5199a33201528d5c6030ab20aec15c81b1066615b436691a98ffa20e442551a7827601d2399c8410e6520ae424882b0cc542ae28590aa8e5b210c39651a58e461c5a8d1c517172946868d085070a1a2e928d0cbfd0a222e728cfc45f00e91df641c877c905b20e441686628edf21243b751158d2e129488a8586a33b1ef4391c8430e45466e1c08492a3331c6441887be8e8720c43a15197a1060d9a8cac14900e9464e10c833f062d049e0938135094d450e8a19088a3170c5c8c584f6a32311d41bd83b2a2f31b1428084ff0bd645e28c7c0d7033601c4234518d850209fc897518b8f161e6c3f050bd8d7e45123ebd0bd0fad46262df918781aa066a3e9c8390fa546163cd878a9013208c40451838c624606053917f849a0912429c8530f021b7e35d86df0cb60c4a8bec7ed0a7145ee8618844a2f319c437851118d7e4442868c6bf02a6421c18a85dd21a145de23984eea2eb01cc1305173843221543c09086a2e321243f6516f908a1ed642a87b4a2db17bc33b8502a2d70e942c3512b8fe644aa8b4c0cb0155459e1a686c702ba41ea8b2c5bf22c7083c1865161868a457e126836aa2671b1c83c832f20f609fc14091328e371c6c02a50798d8e17d4110822320f11c4e3898752902b20542ef515d8d721a4c37051318d8e19ec13f8281226214128adc6c702ba140427f85f50cf60cc2385c70b108d45662208640a2af0d1481b51558d921bea89fd13f0fa5454e3c7836aa2a321543eb512b8d7a13cc27885d522551b8e35d86e282bf1b1c111815f065d453e31686e2a16b1b1c85a514d8d72182c1a2824d0da2452e1b59149908e21243c85147814e387a8a2c6950dc11fce35c885310ae1c4c38588450fb24512387c70f0fe5451627991438b9e1b2a8a0c0ef023d139626884a689c3138403884e484bb44043ae425b84ba01ac12d44cb8ea608d2262c4cb0ce2131289fc83910b144f635d86910c4e1b7a2c5c55b0b1544ee10382010af544e62b0856503c9203e389880f0bbd44de2ef884510aa203a3efc70f0fbd42ae35d86cb108a1c4c3eb8853215544d642487d8a2670fec898c3f9004d44be1fb83f3004d119e23387d8a25b095431f4807900e2162895c6590db944a62b18565004d449e34986dc8f63208c3d847ad8f5a105a892c63f2247211c424881ca243420440d511f88e21434277511d8c421b7288dc2550c81446630b85f6a22f157c33f86150af51d9688088528e231c443b2470d8d761c32403c839100d441610b9104860f0c1c2ef51159012208c3ea470d842e1c323b1c5df0fba208c40a470d8dca216c386876322270934120511184d20c4a887c5dd086d443610e82690635442e09e8118a21311bc25246dd8d761b723d6c7d710aa1eb2883c149061944161288240a2071f5c880c855108943fe4118762a1fb1d8c411885aa1f702bc056801b00d2046a87cc0e7020d078e02381e28e37206438d50f786e60ed287ac035040206940e342bf859a0c0a15ac2b50cda0afa879c0470406078a878c2cf061543be23a84fe81d703b4075867ca1db09cc19450eb82321a9c08d50e984e20b9a873c4ad096a19f2872c033028201d2871c1a5038a070c34182b8a1c306940e24783867e1e0a86fc047040a01d286ec3f50bed436e3778f22a1b3058c0b382bc8e83210c3a050d58402435286bc1450335435602381a503cd1e9642087a488a7114c03a46d38d721e043c487130e1e21143ef84f30b9e1b4a869c0a70315434633084f4a19f1aec34a86e4a19b432436990cb908a1c4c3c088290626176c33150c98b9617443318313218f20b441c8784a18b01a427150c390aa1e02860c6bb04d21a5418d90a30dbd42fe8528536a17b21543f544678e16215a230c46100da119a83bd0770a0942ee21f853aa13315643039098a17309cc15e50b789a214da2bcc55f0af142d6195832d0cda179c36c50b38d4e19f2858c1b1049608c2857c24b046942b636283f50a0542ae35d862d07da1b7432c84eea1531b0430c83f50db219ac28150a78e221e62852d0810fd5427e1c68026868f182c1a386cc8f071aec84f8713108a42443c1870b10ae1b8c2e486cca147215c850c8490f05427e35d878110a60c5432d86e0a13b099c189509b8ab242660db8570a12f065484ac2f906d1424e21f8536a1230c5c2e886cca11f1aec3eb87d90e261c2c42288570d96172436e48118d7618bc10b86df0bbe215c183c84910210c16183806f0609423626b868d21170be435a50898d7a11c428784eea10f1af40a98316a10b093431783670dbe420e3c7908190aa214a83fc60b068a1b4283ec70f10b941ee281867b065d41e6281907788f611f4013507586f20ee2839c6a10de116fe034806f04c116f62de80730b7d) (ReplayFast.packedGroup 6 0x1f34427524d834a15ea925c3730765492642792398e1e47da914c68d2452134c844839b0fb648e42c852478c6e1a741ea83e30b21491631b869d0b32164410385c6a3fb2c2c29391fd0a45490e42786caa48303bc875478d8f1a015291fc4d3094948f61a6835889ab0e9434b88eb11de134c23784d5094a2c0c3e9851d10b2449c590482f905e1ac491dc7d1106548e63f4859b0d610e3e30b838f0af148de17782b6a43b185490e51ef870e47ba91ac70b106948ce09d8118a4630524275522f8b3e1aca8bec84322f948b61a4832ea45723ac47784d5874a18a41f684730d7a1a5c2ad90890fba1f6c3dc88090fa620b421d8435105e162c25280a701460f340fa81a309aa1c5c3a781d4a45311cc2699089094a1f4c3ed478b8f1647b2913c08b015d3d7678985851eb948962cf91458c0a45128f7c50d23de1fea421d1350e16210a911c34d06a9488608887330e11487e28991f6a43b19fc2bc51fd832a148458184d90a0e48548fe521b811645a290cc08b0155485e0b38f5a903314241f48818a3ff14248ff52158fae14e2909c56b2423124c907c7cd1001483615b8a58a4171454904c6090d95481e88186caa40b0334056520389b2141c29b52018e1e14da8ffc3e909dd47f62908aeb23e62c0a8fdd1f323f345443f591f7832a14e28fac2110b8147ce23891f187da13ba8f7c4930f921f6a8d5c0ef0231464e26c86b0a3170fa427951778a3645ae23a84fca28b0e1c2b5514389ae1ac288fc21d0635445606580aca20b085c40650fb86e60eda871c06b015143362cf86b0a1930d34567509d82160434848c7050e11421626986b08ff70fa43fd507f8d7246aa83dc6bf231541de105830890ab1ae486640a9808602a2424c55b2229210e35c914290831b1483b4839806a438a2e6c5cd219120de35c909090631aec842482f8d2e45aa386c62f0e1920a6363907a8f77156c3dd48238d7e4272410c6bf2325206635e9176902f1ae483f42bf82760afa40ac6252209204e02290fa900b1aec8a247fb8d7a447a18bc6bf062d15ae2ac856a820300ac08045878ab6161a0dcc02d03710e260178388812f00a404b4111807a04420ebc03f03ad075601f81d483b700fc0ed41d9807e07621d4c04107510eae02083aa874f01041d343ad80820eb2370c6bb0dc116262ad85888eab21243aa47c790921f1a3fac8490ff51da642a87688fa3215440247c190aa1f423bcc8550ef11cee42a873a8f4320643d0474590321d12393c8190e4d1e7e40c87c08f3720c43cf474d90621d32397c8310e5d1dde3cd87768eb71e6c3ad47cd8fea1f323d9c7f50f651cfe3fa873e901b208c40a47fd904620823f4c839106d1dc641c87708f9320e43e447a390721ff23c6c78d0f451f0e3c687c28f571e343d5471f8fd21c7a3f1c7e910191d3e3f4874e8e8f1fa43a3471d90861c72383c8430e0d1e7642187e28ed7210c3ce470590821c123a4c8410e91198e41786628ed320a433145df902e177a3b3c8130bbd09be3b4826e8e3f1dac137471d8ece09ba02ac71f00a91c5e38e80548e2b1c5c02a47098e2a0152004c70900111c1e38380088f171e2c3cd885f0db947b60a983150cc21aec18b85dd0cb6175c36e87d990ae21243ec84f6a29f1aec8a743138d7e0c4a18dc6bf06350c5635f831486331afc18c46cb8d721b2a368c6b90da113ce35e84f289ef1af427b44ef8d7a13ba278c6bd09e113d635e84f48adb15642b6456f8ab215ba2b8c5590ae10de60248378a21701148855169808645a28d9c561236546460249190a1d7011487551eb8402078a89dc55f227543e601990f8a1ef012487b5141808a4502893c62d224d43be36290eea1db1b1c87650e1840243820f2c04703c9079e02381e683d7011c0f543b780920eda1dcc04907710ed602483b4876701241d95075809241d2378c6c30de141ce361907283d3011c0f441c5806a0712280c6c50a0113fe36284fe86631b1c19845058d8a141227ec6c509f9140e3628502835f15940d7437f8ac60dfa057c043015d16662b085988237011408d411f808a047a08ec045023902b602180ac8157010c055409d80620272083c033020d046602281188af7157c2bd457f8abe15fa2cbc5610b2d16562b085948b2715842c945918ac216420e1c0350385072e01a81ca838f00d40e341c9806a07221c9c03707250e4601b8390872f00dc1cb4395806e0e521ccc03707310ca6363832886571b1c195432d8d8e0cb2197c6c7065d0d1e35c83468afb157c2be45818abe160236cc6c10db1477635c91dca3b31ae48ec5171806a45c28b6c6c522d944e602391388e0b1c1400440a98152023404785f6a3d30154080872d0e2d479e12a824d148947961db856306f619f28f1c5f10446088433e91e188ee11e401351df9f123e7c1618ea0a0fb05fc0bc808501391eee31385888dcb1aec31684370dca41f43dd437986f20ed28eec6bd0d7e2d5a8edc607036e08c28ecc6bd0d76304a8ebc049098939261f3843f086d36d67258db5086239228b8c05d002e071a79fce811b7a10c473f4edf9e7e377c2188f409d2f011402382ec90a73b7c74b81871bc9211e8b888468f031ae442947138e261e028eac6030d9b1ae436651d38ee61d664118758a3a30fb484451cf8a8a066a8e6c033006a321c66f828f1a45)) (q (ReplayFast.packedGroup 6 0x1a0485c52db87c6171a96cc1b70ad94b5e132882ca5ab177418d52d382a64b12968c6e30dc2175c32d831aa59f0cf441152cd8c5e1b8a965c68b10594b26341867ca58f06dc14a52c588e213c2961c3870ae14b061ae929aa57f0d2487652bd94fe10fc545529b86924a6a95dc27323c643b295cc2f50d694ade38885dea56b1b2c3b2c7650dc14ace8f1832ea5631a8c33e52af8c2e4ab63418578a557176427752a98106009a953c62f14814a9631690cea547043c950c4d3094d485e1349216a53f04dc08c529d83a6090294dc273065544163189104a533166c2c9529787da0fa45c052958fd21ad2949c0a70c620912948c07300de13aa947c0a70c623922272c46f09c9485e1328a6ca2cf09a418a50c9819e109a575c7770cc507a610281e8824f166c2bd410d821a049c90b86f516421a243708857214243245818aeb22ce1b64335868109fe2964182815d05f20d647ff5167821a485c37a8127069a0d3c1ac8a59060a0be47ff4aeb8bca179c2809167029a2baa864c10d242e1bd459086890dc2215c8509135024e1fec56f861921921b643408a59060a0be41ae8ffea1930ccc86452179616049c90b8adf032a144426c906f1ebe4a260a384eb24db01b40cd5217821a1864585812709b206549368b0307ea140427e866b08ea1b642709216a4db065426c84710a0e14e43f69135251213c4340926ca51b09341b3528b828a0c2a944ca59060a0be480a52738942418a934c53924b31c3c41e46ff84e60ae2086cb1f024e043437f866b09fe05349338adf0a2e1824365884521860574575d283159d043658f86ff0e060434590812715d6145c56f83f50a0205340ae8783159d2bae093810d16422bac57c83450d9e1d948ae4aeb88ea499c5758adf1633182428b86cb11df2114840914e821b049c086851715be0fd4280814d02ba0a2456748eb9da606147194289a4aa21148618820821b0d1435c86cf1096211486187e90fa61f2409388eb11de35fc6be92691ebe064c0c8925915f211bc34684d3094e0a2424a8493094a1ad40868101077a0bec58c52598d8a11d4877869f0cfa05340ae826324b149a60938d7f0d8a154483784d315f211d4877869f0cfa131c07a923f827204628fec46f247d2c663968714901701a427546ff963e2c0c2878817108a454493444d58b9e1b2a093c6ff024e47f428d8af90a3a2c84575912710b21fa43e9869311da134c23786b50d62129417782f90b360e6c1d28a5916321a041a786d90bc2185493985950ce6438415b439d86961b62093c127163d0a160ae9132824f47f437f851b15f214745908aeb224e215c38588590fd21f4c3e4885b0f7246bc35d86930c5a151c47684d509a611bc58c86b50d6212941ce812705de166c1cd8b130ab2180c8ea882d0d960ccc13182850a2e202c52c8adf0ae20adc1fa838121c2108c2f085948dff1bfc380527790b21b8237fc6ff0cd62c2c8fe86ef0a422be426b92770d021b5452c830509c20be48088fef0a220cd456f8acf250f05748565277963e2c2c2899276a5070cdc93dc219062d1bfe58586ff163e4a0c93d52858fd21e12941c51115be186436c8333069a0d3c5678a59032a425610c82670626430c3c79094a4fb11bc249527ba4f62c8437f8b1f161647f40ca928115f211d493e8aeb229e2174387853b087e2b7c30c90ad02ce1b62940c69309a249fe37090a50a7149f6590819523fa11d4575914f10ba1c3c29d843f15be0fd430c85031e8a1b6418f8358a4f72c2c8fe86e70dd614845758af909ae065429c87ef0fa61fa4939c68d08de1ac4252859b07360e942c88b188dff47f436492730dfd49e6139867ca4e72c2c290851315f249cc585527795f22c2c26b84e1209549ce0ca834524e31344914c6cf108e14e28fecb030d7a48a48fe9271163e1a0433f86d50dea29645898b2108e2156434486e110b2215c416913504ce2b3c57583ed09ee05341ae90b4a4e3143c9385269a3e62baa144c7c90fd220b424a82890d6946668cc844ca4532c0c93992290a1a2b7a864d1ed219148a658191fd24522c84575862d07da1a2436e8857226a49a458f926d24eb11c427b52698c5a1a249345273960647f4938d22916421a24575922b8c5a1b7442b913523e548a637a851f0dce1bac58f8af915d648ac1f69229163149be30186caa4db18640a98acf069a1b62935c08d015d496e92d87faa11f11c4847526987da1b7442b91352111499e1fa84fca4cb1a4c268925fa4be14e2931c377072149563059254a4b71f7c42e86e0a11f143c421908f09de215c92d526185f23ca289fd13f094d497e3f687eb0e16420436585c90db9497684084ef24b7175436e5259862a2b3a92bc3870c0a11bc24987cb0f8a46bc3e0856b094a49362cd920d873616424f0c7df09e10e7657c912710ba1cfc42c87e90fa6216c87f86930cd6199431688eb11de11bc26986b10d6a1294253859b03fe0e6c1d0839d0b22165c2f581cd0a0627840a680a70492062c123821b043e030484e480b83620ccc177828b2419049e2b3858311d623bc269846f0d621ad425284a70786049c0ff83a1021a16bc40587e30e5a1dac38b80a3249a2b7c1f38443086d49362b383fd0712125c1a38100a27716442cb85e1227649340f15255868a1b32929c7650d9949460d481c2a49f) (ReplayFast.packedGroup 6 0x348c1488c84a8eb02d46375473a1021b82a38c63b199d51be39587a5075151b602f805b09d551ae4ca913d134151a60a4946787be13aaa32c7fd0fb9518e2b085a90b3e0e1c5d8545781f244a28dbd4571ac20f146b94cd999b246dc67454618c9e16f2a2fc1330256323aa2ec2d103cd516e0a184eaa8b35164643828b18fd5166146828f19bd4cee182933b061533660fc81f519b1515e1e683c91ab15156990913ca8a702ec0618c4aa84f0aa4a1354519ae614d46bd4cffa7a618fa675cceb1a3e07c467f4ceb83fa07d4675544f870e2e02a26c07100e60c329cbc5fb272d512e558859f1569512617a8a54a88f157c2b082130b8601c418654278abe1594a135445a88a30542d48c1ca88b167c2d18c16a887430c3b65441996232ac1478c7aa87f15a4665543d8cde19dc2b08563076a1322a18d43b19a650c4668543ba87614d42998d74a87735bc2988d6ca42718141c39212a873157c2b18394a86f0bbc1b3543587b20e4aa19c2c3192d50c62978ccea84300cca10542f99d2324c1478d3aa85b34ec1b28d1ea85733742b48d2aa853334c69b83651a31509e10581c6a84b15a414a4ca59ad235e42508ca4a847080c0f2542181d20214894541f8cfe1b62a0ec15b02ae009aa0dd1b106d5506631086e2a82f0dcc1ca54158e5a0402a09c20503cd43e609b90f8a82306940e1534b88e64d2aa07c27f04420ca2a06c581041a15e26d6cdad1ef608a47dd540b81a2036421350c981ae43229ccc4d90d124e6429c540981924862a03c3f50a0144c633d9130908317d411082231081501623984f6a52b201417a929510b1500e1a99072a803082c0e553ff8a1613648be53fd90661ad29fdc4f70fbe21748935253a4a61b729fcc1b715d54fde09c811aa3e319ec27c90790661440e365910323e14fd63eb9202a7e74954891912ca7e31b2c91a86b0a7df1484378482f8c46156c2d1882ea7db04ec08e51318a0a0fec89853eb88ea130a9f4c70b0d994f9e2d486b0a7cb21643f486b0a7c7146c87753ab8c0e0be40db93aaa7c3082412c53df8a36499a9eed3a70d614f6e358923b0b0d4f6636e85d7062512163b887e9105a0a5c24286b4a7af44b49eac6b327a71fa440f53d184aa08c28e1c2f923854f3e13c8328a25b1804896509b870e426a9e6c40504694f2e3578492a793203c3a953c7a6421b72575d36304ca2baa9e2d26307220dcc2614801a35e1f723d9c7b310014f0e10681caa7830f741cc53bf84ca1da29dec62126d54eee17a91bd277346c41b353b78d861a849dac2710cf94ece12a8366a763086418953978c421a242d493970db94ebe42d8859235e1fa42b686b3246f06c491b539da73a216a3fac7f510394d3e9a78858a75b16a49d5c56d274e1aca9d4c5a90ad54e9e3fa8834a74b051c9d1c0d703354e863ad8826a73f09dc08182b8a73b1ff431f539b821243a29ccd0a50db94aee36392baa72f448431e53958a261b2a216c0f301e219f2212c42d0bca10929c9c27f04420cba3d5c7ab0ea14e462f385f508514e3e34185808e731eac39c538d8c6e1bc29c5c07326454e160a3819aa4db051c9369384a71317842f58428a70f01c40cd5385828e13a29c1d0c3224b1e3c1b4509180e601ac23444218bfa4492123c3c30e31087e2fe83430d99086e1e6863b0482091c10d821f0172424220dc6810db10bae20d84210bed0b8e175867305c54b6e10992daa70304bc06e84a102214dfe0cf804d0e9e1d1c0eb859f03714df613e827706114d660639358a6f703d433e42b3841a008407582b326f315d40e353778aee171a9bac49d09c54dce2bb83948003000404b5303a606025a001c28f02021cc43938745012e000c0dc45738ae60e529b8c083018e02aa36fd08121861b7a9b7c7910f1e428484086dea6db19e433782e8a6d71afc32b880d0f0e216c36f46578cae197c9b4c6dd21460c4a892d1250d954d9e15c82bd26cb082c0e2536384ca0bc414a53618a261b3a9afc19f0372075c2b385830b854d761a286c70d824d6e1a0833714dd4d66041809ca6af144c2878bf8a6ab11d4263535389264d463e38834a69f1fa4359534d868a2d829a5c68d09ae12929a4c769106521561348854a61b4c341b353478d664d1632d8312a6870b3c16591b2a68302dc05a8f1ca67f0504152830c9bb7030c05c8dda83b307c40ec533d879635ca99dc14105794ce62af8563084e0f441ca53379aca33ec2c28d7aa35b032c8d680a8a66b0b3408e533380d601a41865331859a4cbe09d830aa65b182c366532b9e423f7c29a8fdaa65319cc33d84c6a64f08741225325810602aa991c071061543ee1e890faa6431fa442c531f872a108a98ec33716954c6e01b8031084d4c66363827921654c5e1f39104a62b11bc24a531382720472988c0c901594c3e0c38ddea61b1d543c8530b887e2e3a977c27905cd139626892ef09c94c2623792a2a60f09e41a9832aa60b181496153038e4e1cc2980c19525bd4bfe133833506290dee1bd847ea5fb0fa420b52fb955206dc60b52f98d121b8297bd1e306514bd60e68246a5e7175484452f181de046a977c5390f821faa976c21725254bae36d8526a5d32cfc21f8b30a5cf17b41984837867220da972c21d210d4b8e0d8829ca5c31a2495a52d18fc21f7c8c2885d25a14b7e26c8538a5bb))) (q (q (ReplayFast.packedGroup 6 0x81410082071f3e3d9c7de828f079a47a2170c2e10e6d16ce015803d0212000c02880db022237ec8ef872504261c641e68fbc85c300ac02882e10e3616cc7d84dfba6ea3c64001806b003602ac6fd818729663b940b28d95295a3ee22d9c00300e6008c1e683bf1f7a3ecc1da85b3038d4dd6001806b003652fa3a4c19f03a90b8601783c50e35000e00180e901ce3b94750874905c14cbe1ea80748e93000c09f8749055603a477280e71d42032499747498006039c750806d01d23b943a2c01b030e52f216ec0b501760b7239cc549033512f605f80b905bb36549b88dfa8007000ca608fb685670f64123c41f072103b61fe8096818f3ecc1ea82b28007000c78c80c71d4206047728fbb1f5e0554377835a818f000c07781788007000c7de8e5b00a20054006814705ba3ed41e680ed1d423eec2a280c700ea03246fd81871dca3ebc05881470056036c0aa937505820d52076c147002a00340768fb307aa12ec03a819909c503b60778ee500063ef40a384bd1cb600ac0288015001a008c0768fb107b6524c03a8d95016201ec1238725012e0ff41c844bd9cb60484091812f025a3a847db8f9f097a1ce216ec3df05b912f60118d051a120f6c25e842d072a139c34181170611031e1ed87388007396c00a8003018e04ac0978f1928ba3eda063c00326f23d9c72d8015001a53047db83e328ba3c643a28075018e52e23a2c3e300a2036c010813d02923a847cf828f02021cac39887490e8a530ca6382c103c5531e06d81010e561ccc088849d1f7653162a184e0a9873e248ef935ea98312d472d400380063652a5dc3b31f654df600d80aa8007396c00193039f6e12d62468fb88007396c01183e31f7212447d88573072a0e442b383fd07c64de47b38e5b00a2036c6828d0929763a8409184b5028e052478c8f9f0176000a25ace5b1a1234141f194bb1d42048c1fe93791ece006c00a800d00420aac27380b123c212d433e80f526fa3b947cf807b260608e225ac4b51f7552ee09e949b885a12f625e84e6a8bb0f8ca2e548b886252f29bcce5b00464dcc39cc0ed1f6112ce27384b71f750b760a380d705550ace01184b31f7507ce0888739075501460288f9f03fe3ef40fb8f6703e63e240f680211a0a34249bc82b30b1a079c16e8faea8bb051ca495379804601447cf81f71ece07fc7de93731f62396c076c4911f71014602881ed0046517413b937901da396ca4d82bd26e6522aa4dc0ed1cb64de4a2e805103da008c34181c729173ec424782d31f6d03b69bc945d04ee01440f680211a0a342407682ad293619f47c4858d03cd4de6010805126f151760288304a6f307b47de81f503c63e22997c1871bf50b4e0a4830a80a301447b381ef265d071e1ee839480a3008c02882d30d4e3e240fa8fbd00a63edc0e382a91cb6123c9b98fb0838f07b401081c70aee3ec42478e5b02825272028c0511f7a07d4997cf890b1f0b2c7d7429f819202aa028c29f00a1014e0a48052853f341468482b31cb6008c14f830108f24dcc7d8848f1f6e014e1f184e680a33414684827d00a23a840f68021038e15d433e80f71dca014c0a282e183023c62029c1ed061901460f68d051a1201440298f9f05a20b547c481f503de3ef49bc8f6680a70144a2e8d051a1207cc0fb81ff1f123d9c7de82e10b1d01460f680511f3e04ec029405181ce396c01181f703fe3d9c7de93731f62014409e932e80a307fc7de802303ee3d9c9b98fb101ce396c028932f891e3eda028c02303ee3d9c0ff8fbd26e63ec41f1805109cd163ea45842c80a307b424e80511f3e014e997830880a3039c72d805300a207b406d80211a0a34240f981f703fe3e247b38fbd03ce163c2c685831f6610b41b8948b07560a0ca0a87a6a8bb4cbc7cf81f31f120b6c7d7532fa65e3ef4a2e81ed1a0a3424a5d82d10d4a3e249bc81ef1ecd52ee09d81ed06154cbe0f681f503fe3e247cf82d1265d51760f6802129763ef40fa81ff1f1251747cf54bb81ce396c0f68d051a1252ec21686830b860f8c1ee8fb7091e3ec2a5fd4b7297b02ac6fd54bb81ce03c40f68665057204ec16a830aa6f303cc010842d053e4de2a5ccdfb296f06140c18ea101de3b92964c271259152d61b983d1072152ce03c807f1b2a059477254b1817e102404b54af8a96066aa56c40d012d52ae03d8096a95302fc04b54a7840a0c0aa52c42d0235528e16c82df0cf95286073811aa93f0b3c164867ca93b084c186549b83e607bc7cf82a91ecd091e02082468557003400a8074853f0aac14f867ca93301a403684eaa6eb00f409187090e664dd408844b389660eca150c2130b85022608382a1055a19f2043c087011217daa4bc3df027a12dc271537387ba4dcaa08c2012821525609e92f0a92700c40678074a9230f7c2a6846aa91f1c9c04b4823866a208a36fc2190dbd523634a82f1232e1b728d1c377072d4686a4691a10a26468aa46c50f234108e606f828f020108be11785d104714dde1ee9376a91715d487a5489807e0f0c2c28717290f1d3c0eb548580de01cc1ca8023020d520e25f80f30235442e077910aa18b01b4862548183de067c0dc547f8426082c2bd547d88d2118c309842aa4970f449254c8199021614645547b8942329aa3cd4791a0a0d94691547986c20d8c6805477811644a2a2cd45919ba) (ReplayFast.packedGroup 6 0xe42aafc375072155761ae832aaaaf3c6c0b19556aab701543e1844aaab315ec2bf83d106e6185c1c855579f8e397478d848d0aa23f12aaac2f91501554e17c8aa4aaa33f1c72e848d1f89553e34684d30d69553631f954b846255262cd81b10af5551e3b78790aa8b050c08355378b5254daaa1c20503c955063b184f4aa23168ca88553f869a1bea3e8c7d1103554f609e811aaa770844130553984aa093452354eda9da13f2a9bc5a3184d54d68088e6b091e4012a99c2f905ea29729a8d3510d610df61be847eaa630d347d9458da82216342bd552f8b8a15eaa96c391281b50342e28578aa57544c03983dd038615eaa94d3cf0bda41caa93c4d3202148ee345861f0b46162491d86b2aa4b14748ad55238c0208d2a90c425085200dc897551fa25a4f4ca63551d906a546e35e84711055546617c8a5aaa2f18fca8ad3d30d614f5e576868f27ad1c1e58f8b1b0e0e2bea9ebcaed17b62f6417a861f0b464f5a84fc1bf213d544e2c0940d03855446896880f1035543e2d485fb235e1d643fe93a9046a1024321550d84260f5c2e3477f858a090487f877ea20318cc32a91012365542e09d811aaa13166c31f550784a24e72a82d335023a04dc15c5503a9fe4f4ca7d55018c62093410b94e8a9ff16a499c46958d2a420486186dd0bae4442a7ec6030ad953ee2d494c6a673189499c54f9a9e6507427f850108fa53de1fd8026a9eb07840d754f388f60fe427e54c78d1e531aa78c03500ca00cc031830b056953be99d82b6a9db19dc2fb445388b2114aa70d4e10d9953ae9ce868906be4d3aa74c3ed256e4a4a9a7c5a9269e5062a73c2130b8d4e7631085fb283216a49ce5443866a06dca69944323855236310834104aa5232a72c341049a085c8ed54e3867208748ea94e1a2f6444283dc1530dc61b842eb85d50cb241eaa6fc5a92985062e31780a703161b729efc47527bd537613c832ea7ab4f5431f54db8c0e16a4a6193a725b1467e22e919ea9a7099c19d93b0a9870bcc34786b2a6bf07bc9af509d807a4272959c6c725654bde36392f68be717cca69548983ea5222044c14101114a563449294a2fb141c8be52718a2649c2951c69b2545478e36391e2a3cb01248f25379866a530a9bac5fd26f14ce62fe93748dbf0cdc36f46578ba6195a984c619267120e634d93088403080441c54d98c42433a071c12901c508e60968238a593157c96448438a1e210a917c68b245d52ee06894ba88370d3c20d4f8986963e22a50c1372941525e2a09496a6ef08349bb53a98bf64ea2a6bc20903894d0605c93409bb703146ed533582764cd23ddc6910f75443635f910ca82f0f44a0b54d587b650e29c6c69d271947ae0d291eaa1ef0f4487b50e1806a4382a69c0f701260582a68c33504a2530aa67c1851c19087e1a18251238e087aa66c353279d522e13b948aa99744bc8c68155065d53263c487df09e9531e17a86b2a9874ee4411438f8b720e3aa60c6a50b3152fe05386310dba216c87f87b90492177421d54bd87c613aa8cac20f232952ee1048260a97308240e154b790561dec16250f3859643ca2d9c3910b660e52a59c6190db1038e25080e3022152b601e81290e314ab60e192ad0389526e023802703c20462a49c0cd2431024604980910bed522e13a8026a8bb184c2fb52798d8e49e29ddc3372775507e0ac815522514dee0f08592a4fb145c93e441587ce10529bcc25524aa448e8918640a6eb094431f530387a60ed28efc625048943ae2ad861f101d3ece30a941e9f1343b43408e298bce1b626cac5010a0611d4294482f9c661284714418b905e062a684d48325e2140a424c4750a4213f2417c73f10b91c1e34b84d3105d15ce71990690862418225ac6330b2112ce1d2859f10910eb687594830cf90b76260811a80a304ec16681188007000c039806f00a2127416e91de85c31c8ca55405180a23edc16ec2e11d42039ca6042478c1e15ea063c0230765014606382e11d42000c037807300463414684805107820ef41e18fb71f623ef42b9949a80a33eec1708ea101ce396c0158051008212cc00182471f1208047b382051f3e03bc77282390e621c6c035801b05ba3c6425a948b075a3ed225ac2e11d42039c72d802b00a2010425987310e361cac3d2800300d6006c1d383711f621c1ca5e4247800601ac00d94bd000601ac00d824729163ed47dd83ad296e3c621d6c00300de01ac39c424785c23a8402084b301ce396c015800300de01ac0288247000e0e9c3d28709016a02e478c8fb5096a3edc2a7819a848f010425982e11d42039c72d802b01de3b940018051048e0eb41d3858506e23ef47d8820d04263d9c7cf87070e361cc411c4707800601ac00d80b901663ed46ca841f0139091e1708ea101de3b9403f80410966039c72d802b000601cc02880db00461e9c3d287070e120dc405c80b31f623ed41238d9489670b8475080e71cb6000c0378073025e12cc7db42e185c2000c039849d00de3ecc8efc4e71f6d03de07b937a9f670b8424e800300e6008c25094ba8e8b103425ec0790e890b8625e930326ea3c64170854f000637ee037806b03351d16059809685c34dd478c8fb505c204a47db800300e601bc2a884ea8b67185c2bd42e185c212f672d80e91dca000c035874485c312f4015803d0006014406d82e10b66)) (q (ReplayFast.packedGroup 6 0x558c4fb558ba3ce05345998a09043255fc5c155578c4a4c762d4912c8047008c0b04e638dee1bd48f3931d06c2555c3778fe321b615440b18fe1091a398a98ec6f52b121bdc8f3958b0dea3f242a1851f1f8a134c98e558b8dea1bdc8f3814d06aa1bbc913958b2ae63eac70187e1059a429c754818506d9562e19b8b40ab130cdc5ab5587866e2ccaac2c6ef1f8d560e312825125af0e1ca3250dd8c264372167c68f25ad080610086f90dee0b3c55f8a49042e0d0412682f906ce1e5487f9577a5262f728ecc6a323652bae6908aeaa1c7029c7064e0186c63ea26becf211c0206147534d1780de01a412c42cf859e09cc10086f70df229244df89bd06920a148ec8c132b0a0cbc9c985e70bea088c68b95770206009c32986f90dee438c37c86f717761434306957d0dee1be40bd854b17ba35f4a80557d81a20272abbc2b50572082434181c49a2f0d241399585065e088c2fa85e704021be437b9393137e26f41428c1323b20b3c524957d0206009c68b8bbb08ae438e211838d2aed345e10086f70df226fc4de828518264764286860d0dee1be4524824d1a2e438aabec34904e626fc4de82851826476415c86832aef30b42ac957ca1c754045ee47638ec6462a167c2010dee1be452482cf042e09344df89bd06920a1494d958318250b3e10086f70df229241268273137e26f41a4957706020bfc8cf9585065e179c2f682cf0aa2152c0cc82c900ea19541ee8fd2859f0d24139832f0be217b42f386f70df226f44df957705fe0b3c363958721c60964068817aab0f0d24139832f050a1bdc0bc82ad23c614aa871d0e31e45561610086f70df20d244df89bd050a304c5248217049a560e0a6958197ba55fe9499573226a1d7aabecbdd0c0e5402abcc60d101955de37b835c8593083c12c420184020b22abac3631c2d533e0778050a00754d4246849120054f5e1b18ff2a3772aec12889d29d57381c0c28eaa9c2f3aec0c28e169cd32c7c7994e679cce122c7344fc1839a46ea58fd4cf1d611c1e2468ff084031bd48f382008c3706047554201963e05740aa86c71f820c7c1918353064a1bbc12d95752af608048858119027204dc7908f1f091a3912100c25b0dea546417786ed0dd21bbc86d85510aa605940b182b9056a19a433586830402131c30d8425282e4ddc2ca93d70e0e3aa41618f8a8c37186c2fb83751fa73f8c7f0848b1fa555d637a86ef0dd21bb412d814d1f56318490c956506da1e543c890ff226a436c94582050426164c9eb9573181e28b410b80a723bd55ce23883ed09ed456631191589f83096c58f957304f23f2437a85430a8e147c7e38fc51f86489c246848b1bfa39747df816b02d2492c1948d971f824e442068431170555ce12d95731f9148ee0e9923aaae7555c28f922722824cc66fe81851d452c7e37a95730dde0d4cabb956f163d438e776818303023aa470190e326613186035806906152c7e37a95730dde0d4cabb86ed04b61b1caba8273065e08542f385f12af255ec86d819901520bd458f89e3160a2bb43008623014e1af463094e8aaf70d847dd55798dea1bbcaba86ed0dd2096c7d5957906da1e543c790ff21b64a2c10282130b264f5c9498a45145a290c35e83ed0c0243aaabcc18f02f2040c082830b00d602a4ab25575860a5464aba557784b60d2418295191f5555d612d8faaaa330bd4a8c557384b63b9c7e495718a96147c78d8183030237f44098ea2aacb3eac7018051030a3aa278ccfb91e3215440b195651f6d55be27f85010cf617d4197556d86820be47cf55479852167c6174e79892239e234cc55b0d32074ca5b4801870e20048c553ad8bf64eb2aa0cfa91f4e123472c553f9fd23e841b18f28a8cb17ec2d4946527511eb628687aca8cb1fd431f42c985921bea400c8010ae144ce17893632a8e0d9a1bac375072d0b26a9f825b05912f5e107830a8f5b17ec2d48471070e0fa4899856a85930b240a6834d02ba2f5c7c4868129661b642f185f921e251946158c11177211c41c3850d07d2409c7e884f504561eb2878c273072e468c1cc802524f201c403981c521e20adaa32d5410ab209542d4956f0d7a55b47f293c11fa20e1ca32556f8b522e7c1c393a90f46207c8968625145d55b62ac86bd2ad9550612a8c07175e1af451f8625042e5502ab6c50d28cb282ca808b849a0f0bd4a7d8367214e20fa5ebcbd7157a30ac1a082f9036e54e47cf94011ecd2f5e3008bd706822acc55285592add2f5e0a68bd70b5209547de93c31ece06dc5528471151e188c1f6912d28ca13da5ebc2551a06341c3008c07147e54045eb5133900213d2164c34d2ada0d341648341157a2acc46588cd0c0215648998aa52adf1af44ea9501151d52161c084229d43122c7d342c9869a4e4c0e482c9157a30ac0db95391ecd0b2685a939304aa000c7dc8f6705922acc46588cd0b5244cc7de8aa50a1a3eec540854b0a8e1864897842302f252141ee85c68593095477281b705f23e7c1b3830505920b343ca832f1d4243fc51f8215030e477aab6c2730d0238a6714832eaad7189431f553faa7e3ecc37d4eb99c2a3cec0c28eb8aa8311c428683e91a2e550284fc6170af2427c2bd5569837e009aab3c50d07d21fec68b8762aacb123472d55638c02189410b8d1b101955860c182451a364adaa89d5132a56) (q (ReplayFast.packedGroup 6 0xe040d884230b022d0c21e8b6b0c4617ec2d4863c9feb110431e47f58c4616a42fd838708824ea43fa863c9a0f01f41008d0715a609547fa953320722972843c75b046940e619b93b929a53fd631c86fb069e095419b903929663ecc3408b172a660c1452e81b70b523fd49e18f70a073086457186011f662c5c2d483872752200c3d1875b103e548c321840d20724f048134d0780fa18e437d9087221a0ccc36a86d7195a01f41008a7104aa341a899d35902ed341e89981b11a0d4436843807d0c721bec100910d0cfe32b453894db16d5421e03e86390df60804340834f2219341e17a8d0706ce2dac3c9857b0fd2421a886ccad29662cd438890db9f662daa843c59b298d36b631290ff0ffa20546d6912c9e33187c2d1951e99ff17ec2d48cff29bd3b9687f87fd048218fc6d6c1cd25312aee2ad868b2a35027e31b869d0b2501f6100807d013d1f9e7d786ef1f75027e04f87e7066a534c17c86f70dea430c3c791e706cd1f9e04f86f506a20d043f386f70dea2dcc12a825b221a3eea3f3c09f06820be437b86f516e609541a8825b1dca3ebc7cf80030fce3c6499992192ac9027e37a83510dee29bc55d814d02a6096c04f4abb8dee1bd455d82550432180419b92830f0e1d6411a8231012a06c46d6500381d2041a6d6c25b1f5e1bbc6d64eed87b60e4204fc9d3154646ec28e850107f6027c5464eeb8a1a462a03ec6f704b601f2733c51d29f1398e8018e672a691d8e28683e90ec5368631292d69a3714748bc4cad84aa4eea3f3c6f50dde150c28f8fc509a62d2a3f2cea90302436a3ccd37102f51e2612a836a8e4f0cdc10c8c288e230e1ca7d831ba74e4ea203ec201063601f437b86f523ce2dcc522821d0e22303c0a9957f17b51c46522851d0a020fec5ed809f815e3bb203ec6f70dea479c141809f0f3208cc03e8789145901f61198625043a0ff437b86f523ce14b419b93bb0c02346c03e8151221a398c7f182450a321d7c38887e50eaa209c39395232952190203ec601066e189410e86bf195a4a0c77587870a321d6487f87fd101a1f9c3f2952304622054896807d26fe523a68dc6f70dea479c3c44799813e1bdc37a91e70f32282419b8219185228b428e93e31442134c50b84411fba15347f04c2988e2054c28683e92992421a3ccc09f0dee1bd48f38da10a3a14041f283fb015e1e647768b828f330cdc312821d0d7e17fc61495611a361e641b54eed814e380a6d0c625043a1afc37b86f523ce1e245ce95890bfe30a48868d1b1cc6380c12293590ebe1c446d08307104e2eda731c6f5014e2f2a614c5ff0c4a087435f8cad062e1e1c3ac87fd101a548c5dbc4010c811e260a98ee70dde3bb204fc789013e08ce28e9406813f1e2437a89f70c4a180410b86f723ce2d5c5db86830c2e30a48868e63013e08cc12283330ebe1c443aa88272a99443637795708467157c4fb86250c02085c361809f048a1d7c3888755104e44b42cd85a30af62dbc0d88637046602a404a819902f5398e37a8e03014e2d02614c6f52b2627da5dbcb5723ba27dc3128601042e479c5b4855929d22d023c4c6f513ee189430082171232245437b91e71cc61a0c3c4851d29e61404a7c85e5037e0f769c783dd0af51e2637a8b3323ba559c5ab431b8402053437a86f70f1214740ab815b29e6479c18d93df24ce19ac5db8a4513ee22344458a2127764a0c34684d30f0a1fa4358859b213e4dea5dbc51d23ce05345db8b73043a4a0c3c390ff25262f6a5dbd2670cd64f7c1fe815b02ae0534141862518522eda72fc68d254130a610e862523ce0cdc18b878721861d6487f87fd0f1e44b41b381ff2b1d2ede8f3891512322d2c300868d09a62edc84f859b2a2d2ede5b4958b0b52545218dc6f70dea479c3c4851d29e6056c0a6831b148a27dc446888b14120cdc30092830432522c3c390c30eb2543c3c78231147a0d9c0d8868318510c6e28e94f302b6053437b86f506361a0c5db8b73137226dca0e948b066e4a0c0df90c30f1e0d9c614c2ef056e05ac15d4bb78d061474a79814d0c4a30a410e8337062e1e1c86187590ffa1e3c1b5818f0c0208c40d88bb69853189434194f302b6245448c8b33283a522c3068217037e43645db881b0eba4a4c5a04bb7a25a19042cd843d0afe16cc1ed855486371474a7986f70dea0e5c18d8b7318522edc1c383371fa23ec40b5816d1cbe3664246840d1f9e15347e6431b829a18949ea8e6306360bd49bd863f103a42849414e639cc62cca1eec3dd07210c6e9ea821d04a2055c886831aa7ab17fc2fd8baca21b09443c390c321fe1e3c8ef836d013e55947e4431b843a18940a6831b221a196c9ea937b8b3616a42d1899d13362c54612941d0d4218dc9bd4e63a5ae2da23c4c14d0dea0a0c37b8e6323ce558c1fe878916ae303c51692830432180431287870eb243fc3fe82312b1e07e48964789a3ce0534ac6836705f60ff41419595250608643c387890eb243fc3fe87df2ae65642acac14d13ee085cac9d57f168156465ed8a172b1f205430095230c4a477c11884bd0c7e067c39285a90e8606e2ac6c791214244d4ab992831681562e5b48b732aae27daab1c6f70dea479c0a6956316ae28b410e92830f0e43fcac2d2931795558e37a86f7029a479c8ee958b0a1a0fa48c595850fba1f848c2928316e6) (ReplayFast.packedGroup 6 0x874ac041c18c0e44145ee40038132026c1388683071e0e342d9909f037e07040818003055607940b682a302260ba433880f8948f181c2b5480380fa080407e833701fd1fe60c082c68feb087461447b38f662a62200c20100fa03f407f87f508021be43fc888f05f21ffe9bc8a468ff31be419b93bb164209c45dc86810d820d3c7d986d91856178c1c3825b18563ec48d193c10cfa3ef43528b4c880301f410080fd01fe10043b3c88f05f21fd49bc8a48880301f45dd860d040203f407f8219066e1fd43ff86fb14921004325864f1a0e304c3b38c2d0d0615ec0d882310ea61d74abb47678df6194c32786470c9629245dd86bf070e1d9c3fc86fb137e26f42cf86af18661a948d9859103c252d4a7c835b0a8640ea200c20100fa03f407f8a491776183410c83370fea1ffc37d86bf1b0e304c4018c2d157a166c32685b11866156c31588930eb22034752823508023f6a449c78711253a963068759279a203255ec6830c1e18344df89bd157a15ec30e8633036230cc5ee82310ab60f9c9e448039776183437d8567070e3a942cd864d278215ac7e68fd1100610348434ea59d4a30cc2cf835b1f953a9631986a50b2252d41ad8fbe9b0f080403e80fd01fe341e3938bba8ecf2eec30283870ece304c683883b235e43fc2b5859f18661a94880863117b9341e4df89bd2a9e48bc5fa8c330d4e146c8d981e129f11d9e5dd8605070e156428683e91a0e30cc315922f0fd21d9a683c6a5236616440f094b5207a43cc80247ff80fa080407e80ff27762c8a2b8c60d066a06dc1c391c30ffe15c2618c7710fd2121414b86b5091a34d25bbc55b0c5220325bac4750cf92d362cf8c30957b1a0c307857b0caa06fc2a394f89533143497e44df822a137c0a547f98ad61fe48d790c3112720ec18b81b5029a4f8c5fa488f957e1be455e47f580fa0ffc2efc6f92a710ffe03e824d149103fe5bb86f916e903f61ff80ff1a0e01f43fa80fd1b0d09f613e802681fb18e437d86190582096c2ef82f904ce0cd4a688895111e224c3009179147e19fc3ad81b10af6166c54c8b4d01fa3ea254cc81f225a188c50c475b84320cd411891d32385177e30c89d50c4a18042ef8aa507ea4f7c54c868d09a6436c559867f0eb63a86a8a912c8eb7166c2d1857b0af22ae4a0886a52496165a2efc3370c4a08742ef912d103a428497245df8c021afc2cd85a9156619fc2bd81b104621d4c3ad90c3151e0c4c1f6865f0bbd361e3fa83ff01fe341c03e86390df6361c722c2f92071361e4ea8a810c4a4b5c5598fb30666185433f8a810bfe189410e8d870c7e207440d882721421d74853928323be39060c1836a9b0f166c2d1857b0af22ae4a0894b5123f1a942cb431b923e0a5c246849106361ada681c6231fe92d363b887e9052e123435b491f8ee61ddc8d7883f2752122c35b491b870e4ea23fac07d0c7254e21ffc07d0c721bec22983fe8aef0e5421244dba71e0e0420f43ff80fa341c07f82550c721bec1a782710d0215dc15b81b10db217e47d986bf0c72096c26d83370432340c11887530eb6209c2c78a3f175e189432083ff101d163e2d491dc8aef1a0436c85e11f6618e412d84db066e15dc7de93c125b63ec42458fb68aef166ca9b86a50b1e164a26dc3371f71114e30c841a883f15ec15d859b01f6462a0dac68d210903fe68382c100fa18e437d8201123e246c49082550fea0ccc36a86d7237629c417c917916d6114c5a68d8701fb18e4a26933322ca51fc8728e61061a03fc07e8197027605247908ea71fbe134c26d848f02223f4439b841f0e3616b40da8fe50aee3db220fc0c301763f6c20f8d9e969b2d346c3c25b1f512d36490944d26664594a3f90e51cc20c3409d81491fbe134c2478b4d1fa21a9ca5a92630991114e03e8201237629c43fa833305f245e45b586390df61b5c36a8255124224746838fd31b0e39142df8e41041252eca5c845304c2007401084290332041c1fa816102ed39068bc8b6b0c023902722ca71066645e45b586010c72391472081b128223a849bb8fad0b462dc4352859313f218749c48217087a08c49d086409d4310947d1854d1d4139160ba95410a863eaa6c3c6391a0e01f410082550fea46ec53882f9066645e45b58fd30df61b5c36a860112425134999916528fe43941868197027605246c3809502ee39040e1801d004205841fa910d085212342a38fe09c8315ec2cd9299103e1dc43f486b70d66123432d82969b0f38ec6ce848d1b0d38ee0b68ea5091a391471d81811c813a967528f1f03023ba27e9c20100fa1bec36b86d50d822cd42868b591fa6096c9508ee382e205ac87c8f171dc6060474f52a19cb2550424885431f4653cc7764fd3966a14345ac855f12425134999916528fe4394186819702924a840e18025003a09ec1c8952d013a1a940bb867d09f23f4a950c55f0b02498ca4f9550a53318fc3118b42a3cf01bc2e351dd8c0215b440187a30eb6207c11885d70c7d46fe3ac8234a37701f431c86fb069e1fd28c5d351092d436e2d486b1107646bc3fe93a90c860e0421e84228feb01f410086390df61fd453882f90682436c8bcc601036e16a49d6856d0cb646fa3fac07d040218e437d868129662cd47d98b6b0fea2d0a886c3f527be2d34237868d09a61ad441d88350ffa1f1c3b78497053a))))) (q (q (q (ReplayFast.packedGroup 6 0x2af617a954e93e70be417a8a58921b177c1a2890d13e5286e0a684f093f70be4aa749f3a4aa2144853884b0fd2096c4f9850f13f60be44398fc693f7143caa78367049a287c28f904e93e72a843a0888e921b4954422915125360d240a688e91217143c96248e984b61d047d745df8dde0d4c2ef810d05ea057427f956f27c6140423e833306920fec08f9255060a02bc42890a7163e0da22efc353021a1a3c17a86b90bbe4954425884510a21df48a890a7068a0d9c1b487410a1e11c44398265059e0b1c2ec818109e921ce12689d08e83093451545df86a6043417a86ef0692495442890a7068a0d9c1268a2b0a1e40da224c68f089110063048400889309942424245830613bc2ee8244871f467422540078006001c1c782ef05f20bd417d84490bbe21cc3a048e7834a0ba2439c5fd0eb220243fe88e70a3a4f7c933866b0cf619c443988e9271a1bc417285e1039a16244f9825129fe4ce41a282172a962d92474c7fd0dda23a44f5925510961fa40da87a10b3616a44f989f10b22185c925857891d31ff487f875907fa09441a282172b1d21ce562925510961fa40da859b0b52168c5658acd0c2e15e4925913a8bbf177c3a0c84d24a9177e22487410ffa0be417a85df0dde150c28f8abd04b621be50d825509a63f122c4c61f0b461a2c2c445df8ffa1e842ef87fd0f4221cc9c68a9f16020d24a9447418a3a1572224c2fd05f60bd417c874124aa2134474851d089209544f3825b0a2e3f8a224c51d0ffa17f4128862529fe4ce432085ab0b4621bc224938d165e110459e44498d421ff42fe82510c4a190487f87590dda36b412885fd165e2434485844891d31d0417a9255109a239e56386a10ffa1e845a989ed0c6e36b2437cac108822b0a3a0c2f505f2495442689fb0a3a1d048ad835310de2704436881586920a123a0c9fb0a3a1ff487f875905fa0bec17a82f905de17f4128862529fe4ce432085ab0b4620549c687410d4209e41739403112617ac8bb9495157920563fe85fd0c4a094432090ff0eb21ba437683531b5a1d0612885fd11ce23a456e844988920d1410b88150e2a08c43a0948093f71ff417a85fd13f61bbc2a18abd13fe2d345064ae595ae2b945a6c25522b12af6128933904b61abc7e249fb8ffa17f43d085df0ffa0944312864110e64e345cc8441178d21ce37486ed06a636b458047a18c3e2af23b3c69f27d5177e51486372806276a2aec15d280d107e3859254871f000c137c76724a9090e0ae93e284370e3c4254007800614b420f83fd0bbe09bc10d800705fa0bec28784710bfa1b2c42587c90f3621148a8884d0ffa1d64439908904aa0d142ee85d507da548c9ba912d017e16acaad400785fa0bec17c850f08e217f4365884b0f921e6c1fe884522a221343fe90ff0d7253fc99c82510c4a090c2cd85ab0b461abc355864109ea124c24a838101be001c5b292af14d509be2ef841f07fa000c2fe850f0d962144853884522a211c4296821b05f209bc2ae87a10dde152c2a184ef0baa1ffc21086af20951ffe1b28f448f430534449825b13820d1412a836b069255ea2aec5fd0a1e1b2c422915110961f2442687fd0eb211c427a85dd0baa0fc41f6834504aa548c9ba912d017e16a42d586af08961dac249426f8a1e17f436583fd108a454484482438c4a11c428785dd0bb20fc41f6824284371ffc00140078d3a166c31b8593039a1894137803b0172086c38b855d000e1c7c3b4479b805600bc24c476b8f7e1e6c1c4426f8c6e1a7497a859284870be42fe86cb10961f2442687fd21fe211435c94ff267209442d586af0d56190424984950ed20e24070876b0f4209bc3de81a3089602e4121480383260db23bac5a30d161aca2efc8030005107e0018775000617f428786cb108a454420f91f314e6177c4fd489384f20d4c9739402883f107c001488f85f20d9a3bac7751006223c4494abd8b4644b2449c5fd0a1e1b2c42687fd0eb2211435c88930d42107c4f3834504aa53fc99c8217165a166c2d182310d062cbc0d886370b2252d42bf48939582275c1f4821721d62b3431b869d1b59223e0a6834925361bbc12d834504aa3eea401c2f50fff17f428786cb0ecf214485387668eeb17f428786cb108a45442388eeb09ea0fb4592825b0ee91f361a995288eeb0d241a282551f711d9e1a293b28bbf0be410f441f8bfa143c200c6cb07ff21148a887fa871f09946184201965a110459d40ff82a655ca059c625043218043c390c30eb243fc3fe878f0462548c99386410c7e0d9c1b581f7016612f41e68131234903f63e6877480fb1afc13491bd0d36431a001c4010006186437c820100fa03f407f841b111e0be42ef87fe800701f410080fd01fe000c3b342ab81f612520e0c21d062d000e1ff8803080201f437d861308ae080407e80ff14924eec591827105560fd49ef842308522fd41c0809b08de1a3426981c10b36000c32382c904b2080c104841f185a505c2cf8595186507069ef8bf509a61a3423783f508520254211838127762c8c138821d0d7e0e3c44982ef0eb207041178c2d0362107e341841e80072fd430989bf137a19543198c3321f6000c5ee8c2d074a167c7eb42ab80fa0ffc10080fd01fe0aac60941c1a35e15640e08a4707ca52121c7c21d06ce1e4c3c887e921424d1a155c1531492) (ReplayFast.packedGroup 6 0x45b436285010a06152c335867108fa1ffc8748fc71a2e0eb2577c6090d72279498b8aee9687553c9468a22963f053400182890bb12c0622b8add8c262b361fa8428945321545114a1f8b3606d23d0c84b0f92124a2ecc001000e1bdc00187a113f22254448815d050a49549f183491096288c2ec8a198fd2553a42ac60b24aa093410b91bf10991e8600180070dee0d1492a884d10a21d6487f90a70f4209341b382f910a91e8600183450c16093410b8235012a000400386f706d6063c1229293168509160ae834902f5000600386f70f42000c0009255108a091451749438d622506245856a848b08743ae82448f43000c3d08000921745141c393ca8e5f156c965471d8c1e1954858857a8d5b134c0da85df831a124a279c59f1769126619c85de8003000c00080070dee495442690ff145e085c122c24d25262f32000c001000e1bdc0019255108a45448e88b428003091400044018d4e478a122c003000e1bdc20083450a1e1b3c42890a7108a454442690ff08e2126427985d9049a453497982448bb30be44ea44f386ce09348f98a18893321148a8890a880311c4001850f000e184c22b83fd0c7214b41418349143e1b3c817884b0f9210042198ef50bea088c9c8842301360e040558493093238541e5812f01be02e422881010e5e1efa200c84522a206ce0a6890a8003001c37b80030d3600040d9955515020d0c3678851214e2b741b341b38002000c00386f70d3618243658851214e1004552834303650ffe09d91628367554c514400187fe09c41608003000e1bdc34d84f3166a2e7c1a4847114160d1412682170c1649544268759046206c411a8851214e212c3e4894312820a0c35c914d06ce02ec0fb82ef05fa0adc15a868301f62ebc24c84950ab206cc1e386ad0e321c54416872500021c72279c003000e1bdc34d86090d962144853884b0f9221343ac91af07fe09c42008b59069228bc1a28217049a08c41b381b105de0adc15a868301f6301c8a283870d5e126a200c003000e1bdc34d840087ff001c37b8acd2a66000c34d86b9068a1b3c425884510a21df48a890a706d20ffc5cf8ae315021a3c22482650bb20b1c0c084f287ff000c00386f72a661b3c4229151060a0ffc3fd8b0687ff000c367884b000e1bdc35c83ff154a34d422443ff80060ffc3674ae5a96a15e256ec24d14152b3600180070dee1a6c5668b5908022cd2566c003000e1bdc34d8a1f0d9e21148a88acd173e47cc5c24acd8006001c37b869b143e1b3c42890a7108a45441a482732aba05347758b0705ea28a61b3824d145d287e1a280028d37145c2878b9e8b9b0ce435c82690d36173486586cc940b522c33e47218bb6197c18947058e0a1c82444c63b20a521be018803302ed13ce28784f290ab27549768a8e886709cc9164233842e4f420c6c59b070215e2003c0030d921bec0018007031a08cc377854b0a86147c28e88550a1e10cc515485586721b3c825884509a6454486190d117c110ce2878bc917c2029c2698e1b1e86204c913823f9d7e060477c423386721ae43d0823f145608643059255109a212c42287d321864a0c189814d0cc2197c32d8233140e145c0a68889110e399c28093e3003a0f9450f80af101a285426984a5086638d23a6c1871c6908fe11f825b049a3f8a11fc517043a1e8442a82c106721ae492a884d108a21443ac90ff2186429c0e08313029a197c135823f0466140430583e5220a2e0211fc21d06721d04305916102a20d9c11a819303af060c17d8097264e08fc392862b0e9a075a42ac33910aa1b3c137810c90ab04343fcc3390ff22b342e8c5d10d991fe619c82f50d1e09a48888acd0f0a1b343f485cd09021ad23d0c3390a1e1e8436747e58c6220323d0c58710891cee0d8823089071ac424193a884df0ce4566418d8006001c19c85fd0d9a21142c3884d21fe430c42890a711b609bc3d0825b031a150c28f851d10dd0636350938d031909be3d0800700061bbc12d86a1067217f4366884b0efa21148618851214e1fe40c685830e760ce42fe86cd10a2429c42290c3109a1d6410c8255250609bca91831306d6054417d80bb012e09ac0c787250fca1d3416d81d71f151cee28b8854831b0ce42fe86cd108a161c42690ff2186214485388db0a5a212c3be87f90e761ff440486b910aa145c0c68a051452501c486c14d2505215612a8fe28b0f430c8a8833910a9095e02380490b3106363f4855b0c3e168c34587750b12161c31f863d0d620bbc17d81cd0782095c1b28481105a098c13582e903aa04243a887c3089610c40c648db84a218940e08e41264d1e86003800315ba0ce42fe86cd10961df442290c310a2429c3fc884d0ffa24343d0851d15ca0ff446d47a1867217f4366884b0efa21148618851214e1fe442687fd271a2c7c3d08b00963f0ce42fe86cd108a430c68d88dd829a208246dc3390bfa1b345668851214e2114861884d0eb246bc46d88dd04320954941826f2a46534c189836b0462054417d82fd017609ac04b87250e861c640dc838527512b76003830f06a92b3642890a7108a430c425877d0ff30bd4347826922ce1fe41b4490d867217f436688452186454442ac50f21a1177e3478854800f001c00185df24aa213487f89f5049a085c9498b3e8bbf001c00185df2a4a2432560c24d25d9)) (q (ReplayFast.packedGroup 6 0x2b5c584877913b92b5e34793be8b9715642e5892b14611fde4e68aa70ef317ec49540078b3616a42d18b09154e30543478c290c6e20cc2c987791f81000e0008003000e1fdc5d18eab173527fe35f82690d1e4d2461447f780061c0c3fb8eab15ae27fc774c34f1f652b5e00187030fee3aac5cb8ef515ae3ba44ffca7705f253444ff4ee9972e17ec2d484d90d020d3c1388f8b103e3ba27c5c7a30fd215b491b86b69deb17ec2d484d9185220ec3fe8ee9925627fa755c4d916053a8628391f29cbf09c408283010571354631b859096871afc134868f185235449a44b038a0e47dc3f6913525a524be2d488db125520964959239104924ae128956a8fef2e545008251125624bc19b80b381664b92003c0010fee001a575c3db0731001e0018b43000e144426c87030d8628ac5818e5f0abe19fc30a8aeb15420d3c138825b0e820cdc7db84e121ce3eea72fca2b1806065472f8561181216f412d87410b3e347a72fc3870a2213646858aa10d024edc23684930f921fbc29c4d0b866a0be49c1882296072c0c6148835185742848de4b4380061c9c5fd4aeb85f2208c61587848fef00045758003066e095426c8511088e065429f836b214e1fda575c00100062d0c5758a2499ff187c2d1868b1d412bae2ff8aeb07ce2f0a46dc81d1036209c850875d214e236a575c625195a2bf43508219066e1afc5758bf90c6e36b43c387950e424adc46d4b4380021c9c0014aeb8ab6187ca88464385f25342001c70300062d0c3218b2b16622ca426c847123ee1fc43f787fd0f92124c1c08aeb225a188c5924aeb8b3616a490e8b2c900313643ebc68f05ea2baa321c0031686190c26c88010fae2d52400c64309b2000c5a185ff088e200412a8cff2402209267fc6410c4a27b2400c64309b2000c5a187d68c87000c3218b4e8eeb1fa43ba8b5c8c872d7c12a87fb0bfe1f743fe8cfe80071c0c1a68003299a4c1c1a9825b042a053432188012a62342c5cd8a070a0e09347e34d0b89b2342c5cb82550b5206547e28fcb1e36051ca5e4d0b89b22f9628391f9258920065ca8ba314020954abf8b7a8c8705341a686431f66144426c825b10022f943a08fc697cb14443eb48018a2213642ff84470a6e1fc43f691af0ffa44d448d8eeb144e1eb612686250c81190e0a6834d1f66190a3b1c037006a1602321c25b0c862fec60b860d0a1a20047c492fa8c87190c5fb95831449190e2ff86bd0f5a28c412a86251a161d8a001c703069a000c3218fb317c9361e0ca836c97cb13645f28adf17361a3c17a850715d52f965f28ad7172e16a4a8f862513fd2f9626c834d08e2141c5f282ef05f20bd45268adb0d0209cc37f86010b520adc07d81b1092a483c2b64be58a0e11c426c834d17ca2b6c30085a90d6e20ec41a91af0f8e15b496c84950362293407d92dc97cb141c26c868f15d71ad491c883c95330d048bc4643869a2e8c56c86431f662e821eed56907b9190e2d4951f0c4a2802001c703069a000c7d986428e23065478f46438a2213641a680070c862c0c601868f05ea18341c386b5107620d48d787c72586126c0d881b701f64b745504643888e190c17a87108c8717fc57f8255123616a43d1881f0c851c4622385ff09b21a3c38886b5107609543fe86410c4a289a003c51109b21f5a001cd871532001c0018703069a1af42388e5f09a62f945858c1717ce1a3c17a83871d560c1497d8aeb15513aae34f898913160d34340827325764acc0aa815904b628cc894824d21e23ec25f2c4d30d7a2f941828d1b1d562c248bc8a549d5734843888aa704aa1124753c79306cd397e2388e5f16163a9c60b4ea58d3e130a6c3d5310e052a66381834d1f661c0c1a680071d4a134c6c38bfb1316305c4c48be70c1a0d041c3869f15521a0413992b3029a3bac40087dd045a1ec454c4d879dd2361c5f2c27329e21a045f282f51d562c22774cee90e220d045534ee9868229525f2c68104e653c47558b0913062f9434f92f725661bb40a68a311dd648ec3ee8dad18293aae38887ad11c22bcc0a6869f25653a960038ea517f62c2c60b84711d4f1a3c17a838726a61ad2752cd871cbf11c472f8b090d1e0bd435a88351ccf44d43fd4e5f870e484448d4e418d6e1ad42d4868f1595385641f90a723911f5e8fb87d70ff5202ea4883df1015361e5fb871115f9346e17c94489a0f30ac3f791f699ff456459c4c2b8f921fa435b86b50b3619648cd857898531a3c95c4bf597ea2d7a609c47123dd2fd6564871116b52f7617c82f514952e7ea26923096872d0c288850d169d2d0e5958507165128a617a89e59cd21bbc46eceab1e511766128862519fd08f68858e68800f1444286800397ee2bf43888bfa8003000400386f70006176411e84570c260fd4214809515de4f7c19c830f145211bc269868d24aa212c42287d30fd2430caa782ef11ba42b433d8671094e0d6c08482e710aa279258fc47d21592bbe19c87f904de1b3a11ec0030bb2001c37b9255109a43fc11e8a2394162e141d6c21d230508f600180070dee17640008b1f27c60ce492a884d1096211486187e910a2429c5a182f50e422bbc30485170fa60c3c35c86c906b60a2480f8351075a0f941fd80af1c3a08f45118187169b11bc72f423d908a430c3908851214e213410e880d047a39021d6c27105de) (ReplayFast.packedGroup 6 0x2c2e50e824d25262ef24f9c7e90fa6134c4ed48b5916a2b2245bc067006e00c4030947d263506ce37981b3116e2ff20d9c1b30a1e495442690ff144a085c12689f293b7276caa741b3836628941268217102e213487f89f3a5262f0a4edc2ef2736129a45acc2909a62d120d9c8b713b649544229151036649544228587116a49524edc8b724aa2144853884522a20d144ed91f315cd276e17a928d23e6283a45bc6f3116e2c344f98b61146a085c126815313b522de3798a35049a4eec5b08273042e263c4c688b70d062f44abf9293029a1d84219929b0fa61ba441c91e317d122de51a86bd1832156430388b683670d240d99306958f2b6417a8a0115870d1494649f386924c1ca668a35029a085412689dbaafe2f42474ce1d1d8206147a248b7aa022f4245ac84522a21e868e88b388eeb03ec0a681788eb72d8456486cf0e2348d461445d996562d6c27a83870f41172e2ac8c1889eb2d849378b5a89ab11c489a870b1dd613d426a8ba4863714cc7ec43198a0e485475040b3a2ce4a1461440078a0e4854962400380021c0c00186190836001c059867f1f660d3418c831b05f2172c5aa88011455172e17c84d90ee90c665548b5f05f2200451940b38c32106c059831909b2172c18d82f90e22141c2ec8b030eb5200612693788eb7166c3508b670b3e06dc5b686370b2627d412d90f5049a3db2388c75b16a90c6e26c831a8b9713641a6930706a605342e58be5068223a22e5c25b154221cc2838fc686372a845818a6c863302cc30c841b1552305c18c944316bd0c66554834125f60d34a6682211466096c0e4824d1ecd02ce30c841b0166136418c85cb06361c443add44318051c4626c830508e2141c400810c8b97186420d89f3060a0d3412d83411fe23e7c283874086372d9c5678b550ab21af42388778863313645508a59185220d489a8ea1151502ce4f98bfb1552305c58586bd08e2156434782650ef22b5c269883317ce531c917869f0b36307431b8593039a52da003c7030c32106c003867f1f660ccc1a6831b016613642e5860104aa086438882f904ce1d6c0d8857b0b361adc41d8835107e1d64850876f214e548c18c829706de02540a680fb031e05da388c33309b233fc12a86a11d562a7c4e586371b5a1e540ca836a8b9713642e582f904aa33fc12d87111f4e3ea42838b53248e13ac0a381951e2d1c46a3f8b9f061a051438847758a0e341a059c7030c32106c0038fb3069a02cc17c8bdd0e06186420d80070cfe3ecc1a680b305f20ccc18d86a1116a133c3818fb3069a095433f825b13de1dd477195408eeb0ccca3f933f04aa0d9caa887950f261bb46d68774916b095405982f906660c6c67f8b5d0c6e157c361825b116a3e9c92384eb00d2051c09e8f171d3e02a40c28df8916b18dc350855f0d8651fc5cf89da81672a6c53383fd0666273412a88b7116a02ca4edc30d267e3f7c09d81451c7605dc354c0f70122058218dc30506361aa417c8bdd05f213644ed8ac71c2a30a24edc2f909b21af423885070eae34d456187798ef230a2354c5cb1d5632b452945cb94ca1d5c530431b860a346c18d85cb15fa32b45a745cb97ba1af4564868f04ca09546188ea68637299c6568a54800f1c0c30c841b000e1aa42e5831b1d562a7417c94d1144d1d5e22293f51d410c6e38180070d52172c26c8619083616a4755875705f20cd4133831b0bb11d5e30c841b0b521d5c4e5881f103a08743f490a10d62196c3fbc3370625172e26c86190836172c3fb8e410a0e276c5a84e4185f2186420d8e41069a27c412d82511fbe2e7c7d44e4184b609541a08fb88fef2a74534850706a6096c12a8fc68b97209426c86190836172c2838a65069a53341a985f504b6272c12a8625032a519478d8fc5070243249c245cb8b52096c12a8fdf0b963f92354c7030c32106c3548bf7104a2a6a354c0070e06186420d86a90fee2a9c17c94d114612f7612a90388fef1c0c00386a9104a1fda2ecc5d9289a2e7ca7390708fef1af430c841b0fed2a6607f8a868fef17ec2d48559139a1fdc10e82510c4a2074a328755060e0e041f2842b012a0cdca9146a98c32106c354882516b6276e1a6835304b609544e0c3411f5d209617c8a988d531af45338aa7069a53342ac85fb139a0854128862529d22a1a003c7030c32106c18280070d5213647558cad15fe294c2d4833504ce0be418d85d98bb24042400c2f51a6a27fa354ccad1a362954584833522f1001e381800709b21aa430c841b10022bfc4ed8a530b5217ec17c86b727a624aa400c2f5185220ec41f87fd214e1d5ca6d8a2704a2361a3abca9d2aae272a354c7030c32106c3ab86d906660d345ee86a9149645e456547578e06186420d86d5060a1aa4283875705f21dfe1a08ff08eaf141c26c8a57138216a42fd88248d53141c40045d9a02e172ea5e83e323cd001e30c841b000e2fdc54d8afd0bb22892003c61908361af423880070d520d3436c86650b951aa65338b5b1592537c13285590d1e54722e5c6a90b962954584875713b9172ea63883b10661ff43fb85cb15ad1aa668d859b0b52168c3548b0914622a9c60a826504a2189431b8593039a52dc2ed877e800f346c720834d0db219940034e4194ce2d6c5648e410ab21de656b8832800f346c00386b7107620cc3fe87f70b96))) (q (q (ReplayFast.packedGroup 6 0x161e16791a10b0e2e945fe87f51469161e2c386ce89030cdc9a6431783661c0a167c9890cae3f5c39790711a360c141678333213e1aec34490e7062e299c1328c3110b21b7431789ee862f427c8738689059e0ccc39790711a360c1418b82690d2a176c4198c2909020d647fe42cf8e5e41c468d8305062e1c1c35d868921ce4a54370885906b2349c7fe8481105a09a416747079312195c854814d0e5e41c468d8305062e2c3c8638b631fe2349438384810165195e32b83411312195c199907115360c5c8638fb317ed431e1a08aac8caf195c4c4834d0e5e41c468d8305062e3b061ae8fe88e0f0c5c3978b0f20e22ab41328d1b060a348456b87790eda1c1c14b46578e5e41c468d8305062e427c34490e721d612141328b4f218e195c5ae86a304ca1a2435d87011d8230c42e988590db943ae5338a9b04d211c42ed50e7a0e21cbc52a84851591427e838909ea1cb112493b50d18c5a1b72865c82d226a4aaa760c47105ea1a2435d951b296e20d40e68ec1298d176e35d85daa193180488d50c78d123074843d4731065390631786dc97d71a948d9472f8e5e41c45f58e4113123f5c1a690871f661a2437088590fd2553c17c8bf71535421e3448a93143a0be486d4e418e5e2fac8388e4109a611bc18b86890dc2216c42c90ff0fa61fa42538c1d2a9e042424282ef06b62734171821d0c5e431a5f5d07113121cbc18b8aad05f2432418b8bea9433134c34486e1206a3d6c42c836114313906549848516892fae5f58b631c822ab2610d25517d12aee1fa8d94946f16a49d4848b0d61283e38586ce8e5f1cbc23a83170d4e283c34490ad0dc2215c850885b21fe05740a69283182d283e36290ad029a05745b1908708a64b246108c1b0672475442290c3038228da397d0cb13121a24838872f069a3ecc55d8bf705f21b8442b913521a247cc86d8a0ea1a31a2417c834d1f661b8442c87e90d6a216c8d7848b21a2436e1a08830a1a342645184bf78d762a9c4e685590c0e54045434abb944a2a6c5fb82f91575432e3978989062e114c55682f921932ab41a68fb3183628dc55dc34129ca0934986472f862e1cbc54cc6390e011cbe838909f15322d7c4c4909f0d12299c17c89ef0c5e1b7442c87e90d6a133c5a784710d76186436086a7062e0d6c864933321961cbc5ae85610c6602a4293914716711cbe34486b30b361864353922f0e5e2d6c55d82eca197045487c9163049a5542864cffd1a4e12344168e6504c643e41734a998d12121454d89cd0c5e1b7442b91351531431e0e69112a16319b413186d906660c4a84fc31721132d8c843caad100228da397c6bb04c61cbc42c913c957719fca08857a890b1a2435d84848cc71e1455d45db8bb6198c4169185157721649ec4657a27a2aec42b448585f2099c19a9085090a176e2ed8656a10b216497c507188a62622829c467258940e61a28341155540163058ff5868a494a7dfc3db09d53ec626384c508ee0ed277ac20304b1262618b86fc92c3026c21448b58d12423a18bc989062e3ec445a8fbf0e06138468d83051dea258423784d31a6634bc50f8fd7869a05748544a1f94ce1de4564482b8d7e346c182846f09a61a34aa78d2f106a27fc415826714a922d64c48ef507ea0c5c7d888b50e062124270861912c2134c7eb86ef06a613f460e866b107e1b6485383331a6925865a2896112c63f024c4cef507ea3ec445a83170e0621244c484d3061e138430c86c31fae1bbc37684fd0a0253cca76866b029a056c36c816d066610ac2148e9f044a0f643c281a70b661fa450f4fd784aa3f4e12d8fc493132a4c3218a1c916b3ec418b8aa905f23efc5f388b5106a553a45ac3171dea1c0c4c58989116a2d7c7e0c34d050922d618b8fbf17ce1a342378fb1116a2aa27dfcfa31de91d6e3ad8b609f630c5c22987029f5b057494d4fa387ea21227c5c06d22e93c5e27e86710de13bd636d831700050b3e53382cf15913bae287920723a13b8e2698a1c8b0f161c4224ec18b3646ca753ca8728862f3a74fc1c125fe2732400c2f910012c2e425925484bb287410e8b0b04ba49523adc6c9168a134c1a2875a9c830be4237868d2a9e20d445ad0a10d7e0cd4133872110550c5e18b86f3146a22d455582f90682085c12686f306ce1e5487f8e3ba5262f42656c5b10ca922de17c92cf2a9e28722c3d0c30b0e2a6c9678a24862f22d437986130c6a49541a2884b108a21443f490c3214e38ec1fa8849116e0c5c69a815d215a32b4a038d1b0dde47c4aa78962995b1a8413c940306a63a5c8f8431787ea2124187821906a20c5c720814d1959390627094d3203a134c5494e3b916a37e692a8851214e21148a883451bf20be49468a2523a2283a6fcca9b23a22a1a69ac9ef14ce341e126888e983b2d144fd8a668f431e845a748b5916a06cc1fa88490de62fa434684d308de341c5b08219066e1bcc1fa884917d228d41268bd125261d843af90ff0fa642843ca84a7038206041b54bfb814e38ca45ac1b31a0e0fd4424925517f62134425884521fe1fa48618c1d1169341e0ae929b195b1bbca034c1d843246f44ee8ae7849a4a4c5734bfba4aa213487f81b317f6305c0ae83532535305e4f78ac116712fee92a88452186212c42690ff068a086435083f510920c5c0a68313280e198432d86ef13e6) (ReplayFast.packedGroup 6 0x57c0ae9039086609cc195826f29e20d144c786ef1081112623a85210a09057e37e871d09c209bc0af83051a3634846928fef09a62bcc61084491525057e38e81d7036605749c9826f04e653c494d843302be17d445b866b08f611f4a82802700ba010c02c805b11c20c2c0cd8a28916f140c0d947f5974a49548a48ac68e3b075c0d9815d04de11d429085050bea10cc1828d1b1fe509be38e81d704f206cc13787e18e7619ac397473b82ba0cbc393c5f50a051c760eb81b30dfa09be0ae930683af1c740eb826f059e2cac30686891f662d6c59c855907ce20444f7471d866e09bc10c81d70fea183418b8485150e09bc3d081d68ae300d401982bc862f18b41f3936a84df075c18b857104de0b3c19b8b2b0de63ecc5fa426f86aa09ba32bc6d90bca212218bc1d7062e15c65b1857113122ab22b8c2cf174e15c47d98c1a862f0b3c18b8657066e27bc1268fb30de62d6c6d08b5e8caf0b3c18b826f0e3a27bc126865709c22d142698fb70de6096a32bc9ef049a06cc36284750de6096c5af8d050c4a195c96b8a6716b60be433f949f1f3d1c76306871d09c21c9c12686f304b63edc2698be711b645645de472789c2287426986f304b628cc12a8fb68e3b06cc23a86f304b61c741268d050cae2004554862525ae3ecc553471d84b628cc12a8d050cae39144e646578d024eda137c6f30b0e09ba18bcb2b14020cdc7d98ba12886181c53c86810db218444978ba284df1bcc12d8fae83af0c5c0eb826f16c227bc564851724120bd4240d149158509be240826f0cae2c3412693ba8caf087428b9209109a211487f90c322222b9a137ca3513ba145c13792088bb3430ca6944f58d3e4fba265c6350e05126e29087030c6a41ca18bc1d7090206cc37e86a1062e132c24d86b90a2e1824904884d1096211442887e92186429c69a84f509c222dc54986ef0cad13d629084750e423a7c0a6850507ca0864a69880d139a18c4543449b96c228d44008aaa862f09c424082cf0d420c5c26584f509c2126c5b08b4513de1834904846f09a6085c126884d0bb23edc3ac87030dda1a0c32786530e39126e37784e10936308432bc4d32069126e10c86bf109a212c42288510fd2430c853872125060c4c0a686610936553c1b3824d1439126e3e487590c1a06cc177849b0e4e19ac34186570a091c9e15b82b9036203ec1188495049a3b8a27ac6a109960c5c24081b30d8a11d496487030e4e27bc5ad84f50c1a0934425885109364712393c6a103661b1423a92c90a420b3c3938a35183218341c3873b0f461fa424d9145245e166c60f8d51268652d47f5473b849a08643b08e3a89370bbc1c387a30f924b0c8a281b10d5e0ad407d849a8e4f06cc23a82cf0c124824426884b108a21443e490c3214e1c9c1b38369250609340a68a310a0a4f5c0c0838706ea0b3475a47278e4246bc35f81b308ea08649418313029a1984282890b0caf0f945189105179d132e24081b30e0618d4378852109c24074269825d97d209745a24317890206cc167851716c228d435f8219049a0c5c26584e117d2134c6a28fb70e061bb4377864b235a2fec5e844cb946a1a84362847510924b245e883fb18320dd405380af070e384218bc60d1a7a3ebc3818bd10ca60f9c318901b101e103426541d789020b3c5958ba504324954426884510a243fc86190a7237a280442a824d03824584189807b06ce02ec13581d683670c5c32b81b30d120b3c92d86890e750c5e32b87e103661a2454d831704e61c9c1a58a1903661b6caae4a19862e1c9c1a581b304e6195c3f0868914320cbc54dc14d20a61b8250cc1b30cae1a2492d81b3059e0c5c393834b0db61a0472f8273125a24c45008401049a13845c4852509a628648c38fe0944b4cc478d47e18e4e06cc34486db062e0b3c32b850d069a1cbc340873b94f20be486d8a008caf1c9c0d986890db60c5c1a6872f0d022a6c17c86568e4f06cc34ac6db0df9195e86d8a24836706cc18b834d0cad1126224884a8caf1a540d9873b0cae0ccc3fd8df90fc22aac51a90a71a0d195e6fc8bfc83671a540d98b0f0cae2ffc55682f90a1a0b3c1a08726961f195c0d989898d021cba32bc657036706cc37e82cf23420c5c4c483051a3640e47f8498986a640e480f41b38dfa06cc00146958d2a0c5c1a682cf066646845d286cf108a45445ca91d116f51cee1a483168d2b0b3c5d38657062e0b3c8d08ba5068a495480f885106a6429c5634317862e1a5226ac6dd1cce215a18bc317090a13544c4873b161e2a6a39dc73b069e135239dc31709aa1cec4c48b0f8a1a2bf623887068e771a2436d87010e762bf417a8269144a18bc36e88590efa1fa416294c72a9e07342cd8bdf03a647645fc473b890a2a6c3408989090a2a6c13886890c1a289419b82190c5e20c412686df05de1d4c39d82b6931312141678a79069e1fd6167848514f21e8634086db0e5f1c0430886d88e0f054c96884f089ab0c5c16791a10d121c1c39782cf0d121b840a984d510ad1cbe5fe83390c12494c3168bc28e0f0b3c3448ba5211e2e5218bc3170e0e2d8a393cba71f663fc460d944d070e0e64813470797fe0b3c3938ba68d2b0b3c5958b4f0ff61f7487f8c16862f0c5c32bc6f30005161e12a824d14650c5e37e831720720b3c8d0858716c21b3c42291510f41)) (q (ReplayFast.packedGroup 6 0x280628d847514021b6214ac33505290dce1b983929593428489a8ac895e713646144ae78cba47fa572c4450c812b663198cac95934b5427b49cd8ab2181435f862f043a203219dc33b139a1e12331c7e90cc52b1e222844716f92b0e2238a72921718cc4854aaba3da428c83d42c785ea0b1a554ca9123b22a7a553d18510be4be254dc4d900f92a4e3168a8a946b031438a4a338c5e18b450b4a31855205fa514c0e92a89287e3198594875f16d43518633075e164250ec09907ee10a21c6c617225e0e340134a198d46131a1c6c38d08450f76307868307b9252e2b0894a9403199426349ff88de20b2400c559100127ce1c3880e907320e43e9831693bb047c8a08b1e939b1dc414a49898c660eb21c5c4550716108a2c6c6650b19242e30785b11215252e23a92b0925f0fd4a59892d8cd613f2485cae50b2924161e98462886b0f9c31e924d086922de216811e90574dc4a4984288ec308743b047678a421d9a407c5a927ba4ea2400c3e72af116260e985888ff31af436e88592196215a356c46f0d591fd631986a507590636269846f0f921fa40c68496890718bc10e9368831b06340da42878b5217ec344885b10b2120c8d787e90ada0a1c35944f188ce13c23f2c16508511de641687db09dd120e2d485590d121aec42d8859235e1fa4241882c85630ac427a47618c620f9c407475b87da1f922bcc60f0af10dfe1c6837e8ea753cca7b84fc8e43420486193d88b97215c38583468b17189c2c544db875a212a265c5a918290eb634684d308de1f4c3f484a5249a06d21ccc1c32a5654ba0d9c1b314f10dd628b920884fb09ec13e431790b22012167c4d320490ac62f5884884df4f041cc83d90ca906ce5548441150d057e36f875280fb057c158834f069a01f419981b309960d6468d83051a4e1a2435d8d1b062e299c8728ac88367057c158834f03660d3419984cb0d1209bc0a6815b02ae0b3c370885910ae1fa4850928318390b3e34481b30d8a0b3c23a86a7062e241c4828b2b14ce2ce489482f90c5a1b7442d8859235e1dc43f483750d6619fc30a859b0cfa15ec13181b105290c5e167831684df132c344815f05620d3c1a68333059e09bc37088590fd2307418bc485043229e43068317150d09be0d982b122da132c344815f069e0d3419986c5059e11d435385030bca0fe4370885b10ae46bc85083ad0cfe09bc306837504320c5c75343ad8cfa09eca898263075a4ec41ba44cb82be0ac41a7834d00fa4222158c07d0df9086e17c868921b502ce306831680fb06cc03e815d02be0d341a480b30562138468d8305059e1fd4265821b08de134c8088d331a5e145c3bc8aaa84371a3c0af833317d2308454986b90435132e2708af30ec2549a24cc0370066398a158c8db036502ce03e81b302ba09e41a986a11d2e02cc19841d7814e386a059c15d099641e203ec15f0366075c03e83051a3602cc27082b1168a11bc2698d331a5e287a158c1d700fa06cc0af80b309c2057c1a8882b0de60ac2059c351109217ac91184f480fb075c0af834f01661d6c390807d02bd02ce0eb815f069e06cc34f852106aa126a03ec333059e136c237880109a606cc16794f30166053427f85010cd611f42f283fb07ba12643b087f90b9601f23b0c76115b10f763b183dc9003263c2e688e08e430ccc390475b859e2cac5b085170eb51c8627082cf09b611bc26986ef0e411d8628b8b0c8e430b3c5a18ad9161a145c82544db84322e245f48af30c1a538224cc2cf09b612642ac838713fe124c58687c910964822059c2cf01664a0c56c8b0d230a145c42892088933306424c8b0889b72e9424c8ad886eb18345ad909b14cd09be5958a7928862e820ebc1b302be075c1a8826f09c20b3c39086f309b6134c36b858704b63f7ca7986c51f8a1bb42c3825b1a2a11841ba8fd9081a101c6ce8fcf010e027403683908e43057c0eb835104de138426d84d30dde1bcc2c38fd289b72d1450e88011525132e0308063033621ba1d6cb2b043242c2158cb4515262f9c17c8bdc84bb4284390830683af057c1a7826f0d420eb40eb825d0d1a134c0d9847b0d4209c427082cf05621fa40da954f0b360bbc1ba84db2346132c0568813015e01b403582e9003a0ecc6a881e489b711b4335876109b61d8c2bc81bf24c6017ca7c47618c1e1c0a1baca0116f609345fd91151fc1075e0af834f09c206cc36282cf259213f41f283fb06ea075c12e80af09a6132e265871d870e4162265ca3117f62f3a24dc4cb0de10eb60af834f04de1a8412e846f0d1a0ac437789f285631d84425925516c228d41d68bd084df1a840af81b30d8a11d4290826f06a213f42f585ef09ea1b5433e827b05b2131c266804907aa53e403184ea84df057c0d9834f093611d436286a1259209c429082cf11b6056c27e94f307ca17d42f781d70cfa0ac4137871d116e51b4a0e426f931a145c13748db8a4243ba45bc5f529ea06bc16d84cd07aa0de238ec52108ea1a843b384c70092045c16d81af004d075e5958ba514022dec5d086bf0432495430581d684df24b44c6890510fa252c4c0860d0d72482410c81d78c62156489b415f8366075c0af826f0e391f8610b824d25391c763f0866d0e5d09be0af81d70366057485a86ef2add057e13781d70366057c81c827302ba0cac1ae81b303ae) (q (ReplayFast.packedGroup 6 0x16dc2da94c70d661ac4523856d0e8e04d417d83c70e2d416620f92f8a0a71a24a0c932127cd3fae1cd94be9faf0ce41434fd38d021b6c29686fc9f9f1a241438b730c66164c2c881cd073627dca5f8b409dc7180c9ca4e6789a24c522ebc6e30dc2175c9a241d783ae4c447a14d3380da4e1a697c85b25991d1e3a7874726bd1ece1c387b3260930b6349908e97f71a044edc0010e051206240925483830ce40e0917b0d9903fe07f88452102276c34486830dba18b47208a1081ff495407f49db93b61dfa5d6c3d7041a171a5b8c3ad16152db60ca833924512da63408ad696bb010401f858a96a73eb437785058cda19ac1a4815d065e17d42824b4f89b206548be4b47896e13824edc0ff13b62cf6427870f147b136490f49db81fe0ab6289881683131a2c2fe85a327e103fe3418681031230b407f87030c6a01f43358a3d167a1bbc0ca82ad06a62da4278814d13b50ab60ca84d9162a0d5457982ad24d12cf6341868101fe06246168a3d049a01f426c8195167a138427a8bd50632301259ecf431f8a2bf668b918693b7054c27f8c048e7f2fec3f844f1a5060cdc126941a83131a0c34080ff00fa13643448a3d1c8221643f486b505de2bcc58a885d0e7e18bc36d866b0cca06540c48d2502120ab41ad90e8855b26744cd8507102a30120c4d3990312141c288814d180a42b45d642498cca1f4c3f489da81ff0004341868104923014344866d0dc2216c42b90ff226a03fc5b48349147a18bc5ea9573014e0534197821522fd03fe07f8bd484931a0c34082490db6266c4ce881506b5092612486830d021a241568b691f5a4a6c602814d147a11c42788e40855b1a04124868315fa301482785430a36412c2698bee84931a0c34082490c5a2f52153c337155509263408683054e2da4587824916290a9e95f8fad25360854602814d147a0934abf8bd484931a2436e885b10b243fc3f4824905de0a9c15686b5091a0cdc73642498d021a0c336866505ca073451e821d0492029c5ea4a6b90b621648d787e914d52cbe36d8000850f34bc5b78b5316ba1be41434a6b8d1228da143cb5316ba34bc5b78b6d169e2dc4344941910b21fa459e8b2f08a629ac17c954f168e0a1c6994b3d969e2dc45b6941910b61ff46a88b3c96a72d3c5b8868909b22d4c6978b6f08a629ac843908a9a4b065493f4b53832a2cbc26c85110a721fac8408e67169f34bc5b78b53168e11bc6928b5d09a21bcc5b681950d1a3b8c59785110a722d3c3f74ee39a5e2dbc5a98b470d1a34945ae81950de62db4268845314d6422c41e870f0a7a111459e4d259a5e34925a9cd2f16de1bd46978b6f16ba3b8c5a985211f461bcc597846116da1444223906a9dc72cf475ac4d91d4f3a848a887eb1d3f141c8fb4e458a26136471dc68924bd34be7228b471a5e2d740ca8e3b165e0d149b0884521023a7c9ff8b529d3f0fd44248e67967a453c5b84e459a5e2d740ca8d35868a49c2697cd2f168e00043498d352009107e20f88569a6b18b459e4d2f9c762cbc9ef8d3516a611c47228b710dee2cf45b68d2f2205391671d8b2f27be2d4c4218857229e2cf271dc375109e1c3c42290810a2e2cf48a78e1500022d7270ac1952175384617c8df9a3964be26d0c0d504c117263f9912b0dc61f7c2e492429b3b0be43594d5184aa2d0a69ec43f216d2d96349911c8d9711142fe8537108e1b2a0d5c1ab05d10a1ea0c828710ae44d48f98b3c850f141c2868b5d165e1be42298b6d14d60be4a0c8859050e1dc43f48b650d6a1acc7d9848d0b360ccc14e81b1222d2d3e3e487e909264f9c3588381169e2d9269ac5170a1e2cbc699d3df16a534be2fe8d258dea2dba224c3f5089134861ed80370086032c8ca419f833e5222682c7710fd24d8caa494c2852f2c3c14b8ad71a0a0d345384d0788e2124a682cad7052e2c3c682859b06660d3468393630eee20fc579877e9a0f06c40db911716d5341619982f5298e20fc8538001239201f2656c41f10690a5e14b8ad780021bf214bc2c1060a32b414b877f800201f2244c34127f10a5e57982f50efe0d0441a876f10660994692829709122b5a656cb0f14e2232c4668fc100022a9403e8af3106a44d47508a8e95af348456b4c31812a42ba2e8c3390ba130ae1f4880c9843445ca088592983b30a441a85d1a1421c2c2e8911087170fcc1c5473b869a1cea60cc6c521b9305e2f7930895b3183c56c494b8d8a252a2c5c6910b15305613d94f49743181c96c4829869a0574197866d174220a25ffc6070b3e4b649d3922e97fb288452183a5142d2fee3dc928e882b181420a4bf98ce213f25fbc3df08c52fd634e8d5097d310f4214451d8a3a499a5f1cbe30a1a2e425f3d1eb2ab12f7e2d1859f156112a6020803d09511ab63e487e90d592f761bc884896c72d8c9374bd18c2a1d8a32bc681069e195a20ac38708292f3ea0b8590978716c42be4bbd8e260c4a5d3c06908c52e8e2cf9225274e464a5b1c59f16c5105621f84149743179436c4b958bf62df62d493e727a618f25adcb5b0fb518f631184450c792dee7a181851c352d8e91a919296c3114c0e14b5b8c2a19fc26c87c90fd2177a5a7c59b2439177e2ef9192968b08741894b438bfe456258fc1950a792c3e58f807d066e2c3a58fcb0d00012c3e17a8e1515e52c3685e8c2b10ad) (ReplayFast.packedGroup 6 0x4333482d979e01f2333c667105a1124511868113c6291458786f713ee01f454d8c29107a1c3c5238e9f14591f6e3ed8afa905b18e43f6c00917f51f6e5878b4a8e3b147403e466781fe01f4226ca9b0f3d11262248feb00f91126340852d09b21134224866709c22d4c510819517823d0c05393110e391e7e2898b368ccf14b434087030f3e2d4c51184d90a5a03fc34086690cce18d427a8a2d1796302c0ca80a70d161c745d1926b015e2e74047945c8f3f2d4c51184d90a5a1a0431b84f5145a2f2c05381950e3a02b406494991e851c7670d92891bbd112607f8449167a3b8a224ca2306a611343cf852d0d02288c37784d901fe1a0c33581951636029c51089f7145a112494492670ece2824a0b871c8893065451186ef09b214b47ad94990fb610f41ef853d08c61fb422490a112191f6e0ca80a70d0219ac7ab843f24ce28223cfc44d14461bbc3cf86810cd62f2c9338b828f3f14b43408a230dde1bb40ca80ff0d0619ac33283870cb2166c2cf8bd917822fd42c9941705b6131c9448f4c889b288c07f868105061e7c3ed8603105a3bac226884a8fb70d4c26c8eb516062d023cfc4d91d4e1f6c07f828317ca113628384d908e21f242498385092a1fa46098603105a4ffc421884502561fb440e915124064b1427780c301be175408087310f3e11342d4863f06ca1ada5f2c4d90d0242dc5f247db8a0e03fc34087db10963a849628ee3216f05340a9929b1681307619c8c1c90430cfc410917b23a942d624e84d709c238cc4ac8813244e3b4c0c08f008e7b054c1f690d30e7a44d4850876589ee198488f46298d1a0e943148764a1630654857d2552292458284fc68d2285426e1eb83b48103156404047618d7e1d825b1c68b0a262d8a32cd145235e20ec26c8511232619649095089834e0892842c6031dd541ee1ad82e69fa7184c22b8fd2a0e301f454d8e9e9fd700240004fd387ea108a7e7c61308450e861d0909c97c717d42114bcf9dc648d45794b6f832a01f25b4c68d23f90a260a68288944700245b447d78012250c3eb8b3501fe1a045dd860306721b3442690ff1445250e004877f12862d4e28984d901fe2cde9248ee292870024340800100fa2a6c4a181950dde28245c180a7163725644e6d499251225ee0568de692b33d6c9888e3292871a0400487d71666000403e8a9b12862c0c5ce49438d0200240008a9b00fa18dc27a8b8309c206540eb8a088faf00240008681128600245dd897b139a2a6c03e8b9d0fae06544ac80068faf0d4c3eb8ae0939b1a044a1800916a62eea4bdc66b0e4e002434080012341250e00486810cd6250c4bd8a47165e46824bdc7270d35250e07f800924de213c3878001128525de2cd839b17e9258637b807c92b3053494d494380fa2a6c8fb491b8e4e2c92416c50f24dd1e2e19c925286eb0e1c1ba924f24f91d962cf93da8e3f5154a6344b3923646a41ba4481846e02f4118446786722cda1f8c54d0aa23d5a1e3cb1b13122bea0d1d15124b90396750846721a1028617a84808103181c88240098eca028425992f910ae44d4962814d0db6002416092c08013028425992f910ae44d4962847109de0fc407f85590d121aec42c882d01ca02048f987c90f3641641e386810506256450b870d03461c7c00447658966028482c83c70d024be442b913523e62d02259c4b30eca4be2259c4b325f2250c82c86810f1628b24a1ca47096718e482c83c70d1203fc340866516ae12cc7f58b328f17216c87f90590d02085c523824d2b091d9634080ff1fa601f482c8765078e541c5e7476590b21fa442d91af148a28b42d4891b036a28249ef8a20814341641e380ff0d0229ac0508bcf20b203fc535868101421aec2ac8a45259a181c10b885b0eb62f6a050d0590d1202844e686dc81433f3c82c868901fe1a04335866510b621648d7872716de02841fe850d228a28b4605859b13122f8c3b28bca814303fc82c885910b646bc5b78fcf0cd61c9c3f490ff0d021e2c4bd897701411e2e07f8fd320b2216442d91af10ae44d45b78fcf0fd201f434486810c0e250c2cd907107ca0fb45c1861308ae25843c5507181fe181c23890590d76156434084f7029a10cc10a8a3310191e2e340878b17b12dbe3f486890b3e2dba7e7d2f90d0241641e380ff14d61a2433290710b36167c7e7507190b21fa442d91af16df181c4a144b3a0b20f1c3408fd300fa1a2407f866527be2d045a5862d21a2134c23784b310b226245b74feb9682434442d91af244a45142cd8fce979f2dcc4db89b9102a303a535ca6b2831028660580a11459291e33587268f171994319861308ae46cc77a86548ecb18cc8ec8591039a3faa3a3c62d0c5e27a2393c15d0e4e10ca1e3c68901fe0cdc1e38337161a0c3c7e9807d0db603fc34186810cca42143d187e90e8e0d645558b050eca2bec26981b520a6167c086898916351d969ef851b15c20e1c8a292250df640fc2cd8b1b0c662f3a3a3c6db061e0d6c34489cd210a1d1c335868101fe1a247e9807d066e1b7442b90a125061a243c586dd10b643fc0a68a470eca28b410e91808ecb42b49f1850317221d945104a4797964f8c5e049cd8d0228ca3b2c3e513991d1e269846f049116d6319920c878f1d948ea40a181fe181c34482830cca18bc10b870d22fe073405091b30b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cdca1485ef0bc62f9c1c28d1f188219342148d13081a1a6c5dd438586ca0e1465f4bfb87c6126a5fac20322712f9e6808cdd0452310a5f2c54f27492f8666d85691a1d21561a2885497b715842b184bb076d2f3e1148c48978f0f64a1c4bbda38e47525d6d41f065d2e8e2b0856528464db25cad43f197d2dd6674822918a52dce59b8c06813317bc2f18098966f15942b18b3696e3178c33481730db12db636c834d06b52d8e2af856100da01ac2e0461f8c3e4fca5a9c5610ac6426a59ec0010e012cdea0e916c9637065460d4b19a85a335a585d479198e33141af8cc295f3157c2b294d695ef335ca388cc295e308641338365177a476a568cce70ad23572562c5ef0abe178c2b183d9148f10a41cb4a4581de51da521cd291a1a0d946644953851a0a3c7bc4921a9320f7c234490d87c2126a481cab30b3e2ae246cc0070ae24aea468c02503c20ed238fc24d04aa221a26ac6890a0e2a6c0d193fc87e32a6c35a427d84fa42ca0c4c05b00be139c0c48953120e23640248045099e23fc37a83f11242240c23a84cd0d461a9c14388d10df224442d1871e87e3243437a89210c5a434442c84d50fd223f435a845305f222720c4c953120e133c48c83f1107a4f7c481890d0a1e423c49082570dee0a1c0c48910944741ac71a843120c52816349900487e3246447f8a05122223f402c805f08ca11044a9890711b2010c0228e2f1da206141f84a0592a6241c50286f71241281647e8b1911fd262682e8f9b0b0a171483649618d3e11d43f249538a5a51b24a1c05f00b6138a48dc513120d2436344868b1242095c14348d98a8651b246bc68b2199095e31b869d04ad20f602d805f09cd20b60c28f51105710c47aa48078862372a3f6c68b17451f96022804909991f5e4aa8953004d1e7e353827b0cf9104e209840510191e06073929e8eff012499744158a22105238ec13b25e11c4e8138e73091e40ca341c8230e265392340c2190c5e1e02333cc150aea164a28ed13d100e1eea282c3d3076d139600386c50bde0fec50244db88de1a4c2ed4099813210aa24dc5610abe170a249c007069e1cba226c5fd0d9911267078f35030a3aca210c007057a0ae4105928a870b08a461e41278dae049c31f4383810a009a1bac6c516e9092610c87f6829f001c01a80330575042e003939f02064d9485c40ff837e02868708599175a164a004c5b122762f9c2c940078fda0a0c07f80a10012288c37b807d0492141c269846f0d1a47dc0ca87ef000e13943e487d30fd2053c0858493092a4d2c3588383070a04042cf946e8493141c26991fa8013002412484490142134c34680ff0d02113424d860306ea2dfc2cf8b630d6201f441a84210e160ce4366449b97b22e0c2cf93dd2449113605084d30d1a288c07f86810cca18dc4a189f306ea2f6c37b807d0a22495a224c0a1144603fc340866b0cca126c31b82570892255c1d687850899112631b851d0891126e511866b0a3a01f405084d301fe1e7c0508a230cd6147403e868101fe1a345ec895b12ae167c8c988352142113640a90ad121a2d02210c0a109a61a3451180ff0d021bdc22689f306ea1082226c66b1235092600486811796199451182490c6e2dc4050444980fa136c771424980121a045e38bcb01421a3426980ff0b3e32b435840098142134c237868d144603fc3358009049201f4314837508921f4c3f484a50d624f9c1cd859b17ea113437b8c08889b1bdc28e8bb088932c2c004424989a61e7a004c0a10d020024226807d0492126a1e3ce7109224092124c0a100fa03fc26986290d0219ac3328249078e1fbc69e844907ea2dbc28284fc878f11bc24e87d325460f1a282ca2300fa028424e84e10dde134c3338f42849301f40ca8505014201f424e84e101fe134c314846f0d1a288c341866b0e3a1bbc12487ef1a7a14f4224843d0c260fd428184231056505c6f184311e9d1c762828a23014201f4269846f0d1a199c3f786ef0491199e05080ff09a618a43358d3d0a7a112421e861307ea1f948564505814201f407f84d30c521a043358665216a029c52189890fde34f49338448893712742918a2d014e42d2226ca230dee0026004877f01fe028426986290d1a288c340866b0cca2e5460789b71372108431b83ad0f0a1fbc69e8449215a20540a6928316e5112634087d717651086617862917b5028607f8feb00fa11342108b0f061e3fac54d807d0142112451186810cca0d540ca849a884311242108681144602847f58ad1153601f40ca86670e3a1414582471d8d0211247f5807d153610840ca831915d9126e24d866795da148418c8b04896718d41aa84f488433fac03e8a450ccd028652384210142199a210ca4701fe1124259882d14461c74210482d91ae2364287881515e11c76937884f0e1e4c044b044b381fe291c3328a230892199c21086f700fa3b8c42290c310961fa43e4882d158a08745b18af70a26138454d83390626198432d8493232615a42cd91b323d63df43778f82884311242598421107a2be2259cb1b084303fc52384b30cce18942d48449144619aca81825115aa108428785130e3a2bc258dca4701fe19ac3938bbf210a2f82523c0090d02276c340844915f6199c51186f700fa291657982f5107e429c1268d8690872a6c2898b6c907b2c3c5a446678012) (ReplayFast.packedGroup 6 0x108c9ac4455a3ca355a1c2c0b50182318a074c0e90302060c62b4241990a0d9464140d981b2157c1208b1714862c8c2b5859b11f20ccc8ea884d235e53f40d88561163a23ec22a86790cd228fc30f8ba11642297415d81710709290e2b5824101b223e42cd8561163a157c58b868b2756292251fc64f16c523e606c824111f223ec2f186690db22c8c2ab8ad306720d6469f456b81b215841208b1d0abe2c5c2cf80d90482157c58b8d550ad62c8c51f8a4319d206dc524c34f14b9290e2af856503920d2c1ab4a3f88aa34ec06c824111f619e43348d4b157e0d7c70782b68ad70364120855f162e180c51f833323aa21348d794fd0ad606c452180d90abe2c5c22a86790cd250bc83f8a5c94870e0406c85ef0bc605d46c08c53085610445714a3f81b2090447c88fb1a960ce42ab8ad2840715842b2820303cd26ce0a3918685e3290c66240e9992e061c62c408b806615942b1808b01d2009a120c24105e229241a4855f147e11542b281c913662752524c2411636292457789f896370bc41a78455163634a417880d924792d8e5b1953a96370364a99490d8ac2159410381e685e3243469f84551a462c6c5f382f1239a155a178c0d908aa0bc46918b1b1196155a178c6791a46158433482f097cf03641ac4b1b808a011c678490d88aa157c4868b1b002a016c8b888cd020e516258dc90d157f0d0446583370aae29c2486c241112a19e412085f1121a0cbc55f833913f12afe33485e30db20904524490d8cd2178c48686d91491290ea198cc0921b115433c814f0672507c4fc42f1856e0ae486a878119e1090606c85610aca07ac120835719e6340417883371a7d0bc62b0856501b207ac120835719e6074c22a8d2905e22ae4486834f186524362b080d90aca07ac120835719e6157c0e98c2729c63402120ca43121a2be412081d30ac2157c61386790be20cbc22a8349157226ce17881b719b9090633c85f1121a0cbc1998a43049615842b280d903d611542af8ced05e20d341a48ab915662afc10b862b04822f9c3af490d8ac2159406c81eb121a03642b08b1b03a626cca0f4a4388aa03647388ea706ba290c68694090476319a753c0d90be219e41ae83309ce315842b280d903d62432678cc99058633c2707caf91a3d340614381d313f132066408c9299f3157c2b18453072d2dd65ba8d6296e72dcc666445588aa03649c59438986b30d41e783cd1ad930d699e8d7a96eb35cc2c28cf896e733042c28cd696db0ff41cb490d86ba33ca22acb7501b230d4486845501b234040a48b7316d934066808d3d9a7a323c2488d749a7b123c2458c909a03322466fcd5b091a3572656c3c9079e356a61ccce1290233d261ac2a5060930be2b085652825306e2b0856307692ed6672848f18fd2ebe6248c4d091e30e25bacb75175b1bf42f186690db12dd648686f915ad2dce0a485e90bc615345eb865496db0c2c03984ea967b15342754b1b91f626d40e98894921b24342f186690db21bea486c6fb01b20d3c1824903972a335a2abc5f10cf22eb222ac56101b2084c2af93230b85036659e8ad70aae1be406c890308aa13ce1f194bd00de126a22ac0d90aae240c59e864d15ae157c2b181c7167a155c37c807d01b217bc2f186690db2106c211943b069a511c22a816722da24342798d5c921b24346ac848b1ad9243629784f31ab51156a148455199d240e2f485e3167a195456b86f912062a6c6bd490387be13ac0a481471631155e06c8ad7167a2be437c864f0ca633a4481807d0abe155c55984d905f235ec5cf8d3a8aaf06dc2ab49038bc6106a2abc5ef0bc6196426c8a811af65354211421187c60842279c56109e60e1c5da8a810d164eaa279c5570abe15846138c0716d62acc34586bd08e2099c9a4919288ab19bc33c852f19a233541f1849b00de081c27484b705d1104e109890c8423084424d40d98826036412c85e315ae104c33786790cd2083c1018b6d05c9104e209859f0ac22b5c2f1855f0cd21b641a6834f050e510c481441388aa104c2af8ad7167a178c37c8c1b0cd21b640b984f31636334a279c55f1342267c59b8507180d11562af8ad7167a1be406c8565038a0724037820b03360d3c58544138abe2b5c59e859b0bc617a437c8c1b0caa17bc209842b0abe17a42f1859b167a195456b86f91836104c22a94388827157c2b18baf286a104c61f8ce10822339a209c55f1342267c2098c4f0a122dca209c2291a1e104468c40d995ae2cf42f4855f0bc615842b2806d00d607142e18b7501b21954069845f08b6035c2098c1b032a1a6a209c55f0ac601b41c9856500d607145ca8be106c60d94a15933308260d3c66f44138ad22f3a06cc06d0ac2157c0358565038a17bc2f180d101b2104ca1c940b09e62b4460b8569080e338a60bcc49081a3562209c5610abe01ac06c913901a20354125856515ae07142ab8c27147e085c3158c2f186a32fc61e8cc1045a1614666836b182e1e546698413175d30be2af8ad7167a1be458d4c1385f24de25bac06d0ac2157c03585c315ae2cf45ba80d501b2335c37c807d00da15842af806b0b865264a284b7580da15842af806b0b862cf42f485e30caa2dd468f4c0f9986089c6634b758abe159403580d3038a2dd25f3c70b23a92b1656294388d3730f46618229197d0e16585803302ea)) (q (ReplayFast.packedGroup 6 0x158c5b6814d077e02e42f886790bc619a422587bd0f3a01fc199832f0db20d1428c8153168101fe05c807f08961ef43918097030e053421e85f10cf253541c1832f198e35246228c991a7e35141ad80cf0272066c246851f2942321a1c1c5ef0abe178c2b18a4702e63344246817518f90b262af9416855f35c42188d68847304e497840d9808a03bc1c140cd819a0eec2a18d5e819b03341dd85471abd03366ad8505199635741dd852d019a32242b085631ab215541e580c301b232d4045816918d2312460b84bd0e521f0c22584310472355c3a58c9a81b3141466582c9029a0eec2828555199635640618d5b0796357429680cd191231240bd8c1700f6025c11c87250e52326c6a687430f8604dc07390f902320b6c377845105060abc61c8a6b01b114161dd854b1abd0f065ce815316650eee0668c890776039c09b83c10ad617040198d5d166e14122e0c66f0cee011402484c88ad70f046af84b70777326c1dd8d5d019a32242f7867702c6140c088c5ef0bc619a408845058066178c89481070132106c8d04413a6ae307c2838c0a8783033464494a119360f048b6816307750f060668c891aba17bc2f186690782332c088c16f02e204421e0c0cd1912528411c8c9a877708e46654111885604421dbc043255108e60668c890302061465a808b18d107ee2af8561288907c6073912883b319342de41118db24682045c0430115037e2b085630a09033606681d91a5607ec0fb8d0f15f23382066c0cd03b234ac09680df1936037411c810103e2044211cc1d91a56157c2b282830e69044606e803d1ab20764695812d005615842b1872b0e621ccc38d83bb236e0efc6ab83b7093a044416082c3121a33d206fc0cd1ab20764695812d005601141e084130e62170430f8c6900761c5439180df19c20a3c11c8101196a036c2b583838aca158c018838281bf03346ac85c100560f040ec8d2b025a187c634803b0e2a1c8c2098731008a15942b18035147e0a0c08080db01be009c65a80850ad731242b584bc8c3f104c398804503b234ac096855f0aca187c6708035148a32d406f81010506072230fc4130e62187c687804503b234ac11c8cb5148a00c45e7461f83b234ac57c8ce10472486c65a45c1816202e405f861e882703340f880cd1ab20f040ec8d2b025a00ac38d803f19ea104c0399138882700ac0668d5907820764695812d0e36010460d8d5687830eec1e583bf1492356a066c1d91a5604b407d802b0cf219a42e08413196a037c47d82830576040457c87311a1e0334634803b016e1c6c1b28ccb01ae154c0cd814702720f02066c1d901f619e433488fb05762be46878d2b0abe159406683651996154c0cd806f038923ee0ec8d2b11f626cc66548fb83b234ac47d8a3f19c2343c5e78d0f03b234ac0b98a34947f157c2b281c8946b0d7c6a04735851e07246704413947e312451a8ce10e6a104a51ac55f0aca07240ec867901f619a415c8735946a1cd251fca3502ca332a51ac1d91a5626ce1b28d0f11f3194c12d45c18abe15840f681ff03f63584687865107c217020ecc8f903b2357424694691ab523e60ec854d19bd1cd60b38cca873f194c13042c9a6e21cd20ecc1d91a1e0e7c66583630592350462485ef0bc6108c0b69359196a1cd60c18c68873f076468785ef0bc60b24624816516e23574211916d091a23e48d042c98abe1594114936519c107660ec8c490592332c57c839f19c10b261648c691a9a2b8c0c18c9b299e32d20ecc2c918d207640b68cb502e6060c66541d98aca157ca6b8ce103b21cb46a082910e6a021465a80df020204ac4d947358bde178c211957c8ad7305c6ae42c981960b2222ac55f0aca07121cfc39f082708b46a0439f989207640f8872302ce32d46ae8c17295507c62b58d5883b30764102913883b307c4624803119ea076464d81230e6a00ac01f839f0e2a03ec33b867915c6343c06080b7199631a4021808302ca515a1cfc5610ac60eec1cf84131ac20f0c1da8d5687830eec33786790cea158433483c11ab507c667a81d91936048c39a803f005619bc33c86750ac219a451a81f100e205240a28d5b199602ec38a83c1878250f422a4a3580da02c438a839f019a035c590439f8abe158455f41f199ea076464d81230e6a00fc01581f11a1e28d46af41f183b22b8c64d41d983b228fc68741d983b202c405e80b70c3d076667a81f11a9a076467a803f0056157c2b08ad30e2a0eec1cf4ad38be204bc6ad910b06aa10cc1824abf854246da51fc13b17ae07660ec82cd1a991d2e26083b88e6b07c40fa8d0f147e35821cfcabf054235820ecc2c119ea00fc3a58735005619bc33c86750ac219a464d812301ba044424e8ae31a1e07c46af8b1d146a01b40588ad323ca1c546348d5704760e7c0ec4a35963628d4590cc69030a332a58ec12301ba044424e866f0cf219d42b0866900e205248f28d5b2702355a569c66f0cf219d42b0866900da02c406691e515a61c5258dca351996060490c8cb4946b066c2a285491ab635641e58a3495c72b8c88a8c6895c706144d9cccb1abe051406a94ae91f728fc47d8d610d5e26cc6ad4ad39ab20efc6ab4abf877632b41e18a4997b6355a521c0dd23d123ee51f8d610d5e23e62a88d5a8c3f31a49928c488ad702fc624856b017231a22b5c5ef0bc6) (ReplayFast.packedGroup 6 0xec650848f18f10e1654d8d31058633ea170c03b0abe15845da8a9b266e0b846bd42c9816a0afc04180bf00aa02c401d8ccf1ada066c09f848f191902d61648083017e01546678147057e02d2170c56916210b2605882bf270a0f7c15f8083017a01540588cc30ca611a215fc08300aa0afc164854f0a823352164c0bf00aa154466742bf810602fc02a866f0cee0afc26484c703e2152c66742bf810602f402a803b057e0b241c2839f05c2122c651439f807615846688d150a9201fc5fa8ca51aea4cdc2088b8c870b00ec1c083838bde178c21542e1817a015401d855f0ac2154c6618ccd00fe2fd42508b73171a0e1c5f642c9810602fc6b6803b091635ba15fc5610ac60ee2107c3d32879020e041803b00aa30f41c08c51057e083c2a28bae857f00ec1c08147175d083e02a8c3d016b02c40cd408398a2015461e813f016200ec627848b239e313202ac055017602d461b920528a5015602a851f01624c9202ac0b501060afc02a807f01621674107839e857f02d404181f118d600ec02a807f18ee15942af94d718b615a401880b10ac20f7c15f8c57054a31742c28995232a2e8c63282c316210afe05a8083292e31d2152c047040646545d14083810645a402a41f18ac2158c981407f87c201fa0ecc371074d01561c2937100a9071e2af856103b10336326846880770334a6a803a81b7157c2b28ceb29ae336206cc2e10e2901ee2af85610b52168c4ca4079808a07c201dc0cd0abe158c0e380cd178e00ea02ac0c10176310201dc079019a50ec61a82c908aa141428f861f007631c462d80db026600b40fc80550f8631bc164855f0ac650e403683d1072e0ff4228844b0c7209842e1403b80f2033401b855f0bc615942b1803b0266517c0928ca101ce01140138a1d072d00ee30f8079031e16842aa80cd05921154282851f00f630d401b866f0cee0f2c01d8cd903f207f40238c2f19b62cdca1c82d100da0f4413084c9054900ee06682c908aa0e0c01d8079031e155438a8723030a03646598c950dde0afc16692c106b1036623380d9299e311c6a787451aa5119e06682c908aa19e43348c9f19461d1461d816d02d20af4a269438870700b41c1846702d232aa30fc0790a0a01ec63b83cb197a061465394cf1aa9170e31d8c63086234422d0c079287601f201fc041007e33da28cc5191acd141606685ef0abe178c2b1839726e210a204bcb2f0df501ee04b807a859301cca1c407b80f6167206dc041059231aa03dc0db019a17bc2af85e30ac60f2c03d8169148d119e0168029187d0f2e0c18078873707b489c8cd881b701e461a80cd0bde157c2f185650796517c2149439282e017c03981c50b3a00ec0c185a101b632ec2338c7a81b70e0c33c86690576178c06683cb143a00dc89480db0bde10a403c851f283e05b436c8505282a0e6a2d0d45902da51022cecc7718e21abc632451f818651d2282c5610aca1c5466c942328f10e6e62a8c8b190e32342188504870700ac0168c7e812f025c06642af9af651ec6b542a58dee14aa097cd1306ca34b203cc0cd012e01e2076c5530ca61c0a03dccb9197a1abc658407980f601e4066839b0a9631d203dc079019a157c2b18c59038e2f1c66b82af197e07e40168043006e333c1e6812f29aa334403d8cc315ee031407694ad192e039c89480830d3504d614190f881db03143df8cd329aa33442af85630a5e2db4228407b999e01ec05f8c3d010645a203dc2af17ea032c097808b00f64c9461e407b998200fc6548cd7199e0f3465f81f9005a157c2b1807b026a1c5439180ed072d04d6a6a8cd1026a04a46628c9721f20a941168cc6825f335c66783cd18fa4dc461e80bf0706147c096812f198a3484668451f855e32fc5fa8cc1007e335c0fc802d0abe158c38a8723243632a45b694aa87074dc434d82af99ae0abc66294d50d5e3342157c55f0aca4d9204bd371158901e6066856100f243dc04b943907b20abc2a5839b0199025e2b090f7199a10c428f4079819a157c03c8097282e333204bc0cd178e03342af8563038e187c2e185ef0cee17c433c855f0ac20b246b58c8b012e0f2c1fe816502e62dc42818d43065e16741c18fd717b116765ea833f16750e0e01583cd017200ec2ce85a12332048c0978c9d1aca35a42a283828b87157ca0b8d6280f3033403c851f178e170c30fc16f012d170e5e38c8d29aa35b42468d6e8ad704e40cd407f8abe158403f451f978e333a03fc65123e901e603c8cd300f201fc06645199aea1284651407f887a01fc04b439b9a6650e203fc5f10cf2157c2b2866902ca2dc40b9816f065e351c64893670abe15940e4851919cd01e61cd843d077e033403f8079012e05940b78c7b08ce50e228cc2910a0b298419f8a8c88cf0f6c2468cb8812f17bc2af85e30ac6291a03ccca908ce02e421e85ef0abe178c2b18429187a0e4c03c840d012e0f6c3948cd10f8614bc2254467806e178c2b285630cd203640b686d908ce256ca0e8cd5199219bc33b86ef0a4e14ac2a184c888cf15942b18505283a143c23345058abe158402f805d008e25442e18b7288cf05b46638949283e119a03fc07f0a2601fc29786770bde0534281855f0aca14145e28bcb19f22a140e481b729aa3392282c50700fd0f2e2af8563072d0eee3778526870712dc291407f8abe))) (q (q (ReplayFast.packedGroup 6 0x266c05889bd015626dc30980df006207cc31a8655067a1b0c005800f010217dc1a4822483e700d401b8be11a3d0206008800d000e119c4cd86071116085c21e80ab136e02c44de86f7131a255c2ac83f512f21af43ad87f1240500c6008800d000e119c05589b7016226f437b898d0c26222c018803712ae266c326842707ca0fd44bc86bd01021f7475040df8022093444540ab802218e4033400d801a0044033c0b113b5018e703823b1f1d0036006886900c6213487f8217049a1012031c00d00224954463400d801a0186058801115ad00360328063061a019c37b800d0686475442587e90ee221348d78ba121320be4a12865b1536422a006c035006e037c1e582f906861bdc4c0888100c60184006800b0156066c0ca8f2906d21bbc3c88e692142046441183531211037e37b807d05f2166c1a18a9b01be4d82033c06500c60c34008806100ce0be437b898d033613ac54d81951e5d07c6133833b104502d605888910b36167c04f888480230044032838500ce02d437985c700c2097c19e871f03e2018c186956d074d07c601880351ede368c1168fbc80230d3c00882f1069a0ccc1c281f100c6019c27585f105ae07cc5ee876683e70e140328063061a003c0f283b70de61a840f880b5001a046c17182e90dde098c33d84ff029a0c543c287e905c222040f9887c85c307c405a807d03e622ec321899683e707cc32c844a85af01841a681f100c60034005819b05c100461788385016a004403386f30daa49141d98067070a019405a86f30b8e027c31b848312960b5c27a4483870a1bcc05880028897427c49242f180ca018c18681f100ce13ac1788498870b02c405a899f0906112c0db8384890702c405a899f11220d3c1a688cb0d062472225c0b1112209348da80351ece0d041c2c33d1195012e0258e2483e716a42cf89a483e302c400040e98ab2156c4cd8545135502c622580b101d218fc1c240e9816203a422585710436120c46140b1889602d42b8854f2a0e02c40f9821b090622ea058c5712a0e112c05a854f161a190c0f880b11175120e1a5833c870b1a240748571006600c448788c304ce0e14720833310ae428488f814d02f9112e2a780e9136e15c412886890a9e03a44db85710c5e541c10d8e411336231c42d80070ffa00d401b87630afe17e4a844403881a3f321c2c267090503a62b8854f049a187c3448e4110be429c20188c7067a0ccc1c2883101d223d2201c61f016a100c31f88ba880715c43448e4110b643fc30f824d042e100c199833d080b4a4c45144038ae21a24720885b0ab2181c4088611042e093442f90a70eb2187c8da803300620dac11a818f02fe0f940188037085619442028403089519461a7889e8c7f0d3c19e461f843615c22f8c06500c60c340198037057e226a2b8c571067a153c445834f0ae321a41a085f1110e153c445857110d2018c03280670df20c3427582f915363fba2b8c54f11160d342b845f18c7221a42a7888b016a22040308033006a00dc032825f036e09547b58e5109223db22ebc5fd0c42170e3448ff48b431a24929459d899e422a02bc057001a002c00883dc8a8b183c2a2457190e21214434454fa4aa211484086891c82453c43b4545806a00dc5e1451f908a141686190810bad12f612a919729b1119e01a80370c2e160222ac6210c7d112e01b8fd087a3188489643cb8c1e15f2074c2ef01d10ee61a4833c876f1864018803707ea10aa1d3c8bb0b52230a1cfc03d24410e3e84990a5229d0e1617a836686e7061c74c433d810653c2178c2f505f2225a170c16110dd0b2676e930f1d210afe17c8e62854b1a7c9aa420f874a4422101c8f5161e24520f9c909016a24520f8c8e3016a23d209fc6c90e0503a6138814e81bf48d435b40bd8d4e001c1388374816b19fc5e840b1869e020e00382710ae101fe02380450cf619c4176404f897a10c41c7404d87a20dca025d05708624152002c055007600140258c9702de328c2488c788097001402a80b1009a05bc0258ccf01724c9462c404b80aa0014026816f009e05a465480e90aca157ca6b803b070205bc03f89030cf205a42f88175065e331c2f186690db215845fa804b03e22dcc0818287155e0cf4612404f800a013402a816f02ea157c2b28cc3016e316402581030392303c65f404d800a015401d804d02ca31f42488cd2809b001402a86770cf203e4025804d0cee19e407c8083000a00c405885ef16e2140c05a80b9016e013c2a783df017a01fc15280df030e32ea06fc03b0702158420991a1013244a40248c81092200ea05ec187195d02d601d804b18aa124463940839a7a00ea027c187196d01360748ca8809700c42b28563076d001604180bd016a001468a803b09163462002c2c9016a083c06f82bf00aa02c401d83810abe158403f813f000a0b0410190d7192e334466b8b73199a12845f68af9172900165fa813f059201fc05a820f01be0afc02a804b009e0134058803b05c2435c6688cc116e633341b884a1075607cc3d48005290d0b8609f82bf00aa02c486b8c96827f0b2403f80b5057e015409f82e105e23312170cba3040601fc334820f01be178c57c82e101da05c436c42f199a21abc66b413f9746080c178813f230d083e3378677041e132209fcba3040601fc038813f287a2be406f82e1070a) (ReplayFast.packedGroup 6 0x518c01d43938a26499219fc0dd02010c261689232858b0bb417280f32a150a260ca80368467060c6e542038a0e144c4be41db83b625744c8805b0086017c10189bf09d6144c54d833f081e0a24718420383b625744c882031376111419f82330a222512119c23307ea0c2430c82c48407076c1198611040625141fa8309058b2b346ca816d1f65080e0ed895d132210fc288833e83b701f416282030466006402f8393088a076c1fa83091b2a10142138435076e0e5421185130c2626e21dbc043076d10d603e82c5072608cc101844503b60c241fa801900be14cc8a788570e1610d4309931e886b26e49378998884f103c29983ca880b05340b2815d159a184c4dc8999104224421e5c049008601146df84311d25076e03e82c50726076c1e58405081f01240218045100e3b2a202c445080a24ea1e5c1db00fa0b141c9844512760f2c202c533080a144c49f440580b60164024804300ba184420d819b061a228417c800e8797016c02c80430512066c0ca8de4876f0a246f24393876e0b141c981db014e21d21dbc393058a0cfc10182330032011402f83f51b2a0edc2488395084a3b140b281851e910ede11983f51b2a006402f85770092010c022816902ca38fc0c28db48727080c00c804300be0e4c1ca8e20872708cc02182c51c5e14a423a833f07020e4c856842502d212446dc4393808601f41628e2f0a52076c3168233229e216c42e87b90e1e10dc2ee83e51b2a0e4c0a690c102ba23f21c9c04908ea011446986a70992133c58f41db80fa0b1431682030d76012402380190086017c1fe843f07ce0e4c19f83b71c9238bc7138df118da38843db87b90a52103c1b883bd060e216c24e81a1254a4b3489e83ab0f56076a1dbc43f008a0edc18a81951d290ede21f833f07fa016c02c818507720edc208819b1e910ee602c801301390ede02d80590336363219fc043008a0cfa162c20300fa006402f894f058a256c18489230726144402d80590772066c1db43b9870e253a1dbc043008a3d2c71181851d8d0c26119801900be0fd430c931e858b0edc42b870b1dc5080e16282030612229c2e583b6867f3b3c716828980b6016402483b884070b14144860900fa1454101805b00b201240218045067e10fc7678e2d0773066c416433f91fe0cfc28f86d08513080c1628233061223fc49183f505123652184c07d058a144c02d80590336012402181951ea220ac6f2420380fa08cc1dc820312460c24170c05b00b20b82101c27300fa0b142af82330092011428a860904060f2c294894720c63b5434984a11a490f2e00383750d0e4ad2101c2c500fa14541198203061314a423a8726858b157c03e823300860b140038ee912b60c2413983b9127e10fc1f3888d014e38bc37285290d0e0dd21dcc23307ea05746ca430980fa0b14774855f0466256c02d80590092010c0cd819505763b7c29480bd06b10b1603e823300920114162895b114e51b418484d7128e11d426486730d4e235439d8b0d11fd0c26344830921020ede9668878861320cc84542c580fa453c42c87e90efa1a24119805b0092011402e83b711920ee423a859d09921a9c35188f7061226bc17994c304ca1ad41628585200e14bc80443b980b60124021805f0a5225ac27484d70ae50ede1db807c85c3080c170819b05750ede8a788590fd21a241db859b23250ede33f80170032017402f921d038616ca1d3c1c3222d0e161a58fb285e304cc09886b481470f9c22180a3086d08ce02180450a4e08cc178896f129a0c5415d914f10ae44d419e8dcd030255ca19ec049008a061419dcecd08623b4218ac05b00b2066a170c043008a0b82178c05b00b2066c18a82f112910c560ca85071ebd0bc6021804504060aec170c53305af38bc0c28ed0857701240218f571bce10c47a942778a5e3d5a119c527132225fc4ae8507040701240218a2283e70b6433e414f800e0aea074d3330335037e00382cd0609036606490d6816b00a406c40b182863efa055d0411c3a10c48234083817652aa040c5fb0d1a135c5be40678d1a135c9f340658c461ff43dc84410869018611d8f9680af18041194037866e425201ac26505e64b1a019c00704ee0af2018c44708822ce2008c3631c0a08ec7c6400f9e5a37742188f2a801b002c02291a6801700c400580331101002e0058031001a21b4032800f03c6004443880b50ba220d4a63400d801600440188871067201840068271029e0bbc019888123aa21448538369006a1bdc0ca887c806b002c008803110e20ce40068271029e0bbc01988810e3e2ef2019c00b002200c44388339001a00d401b938f0bf2183c38f8219006500c6018824d00160d14008800d00ae24245de82ef029e09c417a88ce80af085c126800b068a182c019c6cd001a211442890c3214e0c4c1b3826305de053a018c033006a00dc00680070afe166c9c7860f00160044018890e806700d401b800d271e183c126800b068a182c0198aef0d9a23b44288271214e50dc0a74033806a00dc00680070afe166c00580318c4a4fca008c3b90019002e0068007006600d48e08011122a080c008888b001a09c4041814f06660bbc9468011001a002c445803100ce015c4cd893d0c0a03a43c7876112ad019e008870280630044033801101621bdc4de400ba36a0044006800708ce)) (q (ReplayFast.packedGroup 6 0xf6caaf48c780e6231a467c275029d232e036806909cd231e03784e691871e3c74544b189621ae2213c4271ff922f69b882c880c3018470e48bba666120c63048a38b52168c5d4408f811e02ba450c1a703911976285865c913f3d9c7cf828f1cb5226e1a992ee912f18e45ef85a9155d224642082551f95222e7a08fc306ca3fe2443c5a30b523092442c01d1109132e0ca84ca910718e40d98445158521de7e583652001008e31c85610b7a2bda00fc01f00450c8e191867c89630dcc25888830c7621da436c86d1e45221601081608be3179c5f140f981f217c2441c8111bb121de77e81811da121c64388fed06c63e92431c0c110c51ea643b87a8910302dc431487d83023bea43bc3651cd121b64368ea8816f031405b48758122009a0d4c1a90392159433e487186c20d947da486f9dce061c7514847888e11144914841908e132a258c8410dde1ea2164c2c9096106ee0dd814e90db061470148699fc614cc7ee47a986e61ea2431d3411bb637fa265c5a30995211e2d48ac68637211c18d8fde908f14d42988fda900f201c6db484185921ea2416c197033201d2043c2570c6e021c013453b8a1614ea043c087012205da415ce4b1c86060c6dc40b7816e3782411c5c504ae01d2410c34f0e0520560c28e889023061476b4807830a38f23ffc5650bc619e4956814e8ff3130408f41f38dde1bf208cc1f302311f7616d81188f9f3ccc79187cb86be3cf23dbc28d05223dca3d9c2eb0139100613c8400821f1a4c08744d588e2135220bc471082d12c67438edd030a3742164c2c9030606046e241f3896207ca1b9c6b906e606046e646b99dc20dcc6f345718ae21fe225ec2f50979197630582170d720fb4318865d101a213440b465d8cba440a3d7c6bd088e0fa4320881d226a2b9c18343e1834e070a066c3e101991eae21693f6873b001c1ce429b88e20a6a1b9c18306e51ea66e78edb030a3a123cfc4d1217e2d923cecf7f1ffa0a3c73d478f8212214c0c081851ba91e166f08f1104763c723bfc62115251df63be877f0f0a0a3c740840d1d051e1680a840d201d1dfe7c0840d1f091df66c48da9051e364a171c045008e0b8a3bcc7eb0a7106a60d481c883e307c4963403180624ba45af403180622cac2228b248eef3a340c28dd68ee7001c139834b1c511da63448d9c8ecf3ddc7f4828f1cd917ee0ae85fb066117260a985c88da327fc42c46ab84ea07122efd38325fd1766003834b0e5d13961fc84e48a7714ec42386d08adb1e8c3f4856d0d6606c417782b68bab39d41478f7a8ba7188410c8255066e1b7c0af936b10362eda2dbc26709b515e687090d50b6215e22c7c6270c424a9a2bfc377072915c62ea85d30ef115be12a824d140d069602381a50e89105e4f08416898709c415b441790ba4be20afc2190c4209540af9522809b01348d18aeb098503ee07d82ef05710a6e26c85de853304140a741df83be16dc5f54293836e15fc14a85d90ed908de35e8c2a821f043c89f90ce81fb03acaa2402990c600a44b8823713521d4c143802d01fa26c414988bd083618444d18219066e10d4310815e85270be414940fd846e26a4014897101fa3ecc4c988630ea60a1c01686f313460cdc12a858e852708dc4d4802912e203f47d9899310c61d4c143802d005e00ac1338335052607c63b991af213103f6431802912e208dc4d48753050e0ccc1a788bd04ce00b401594d30f0a1dc414d4029846e26a401680290a1a24dc22988bd05f203f41a6828703e2220a07ec237135200a428689370a0e261422988bd05f200b47d989930df200044d18689275900a601488bd01fa264c2ac8417050e099c35e802d005e00ac238879b0f961f143e791af0ed21ddc2b786ab053103f611b89a9082e0a1c01488bd04ce00b40158fb3066611c43cd80fd053500a611b89a9069e00a47d98992805308dc4d48453126e00a40168570882f08dc4d4834d005200bc3b388bd08e21e6c3e591af0f6242644c9867f296624dc1f4860d082d1d9e11b89a908a624dc3068237135200a40178453126e0fa420b87af0f9211c43cd4237868a182c014802d265a21343ac8237042e220a03cd20b22de4a3a005c00b00f11d8e005941e8aaf002c2ab476180162cda272c00b09c91d6e005877e84fb002c13e475380163f021c6c00b07191d2e00587528803002c2004749801620523a2c00b29f11cd6005919e8e67002ca65472b8016526a394c00b29150a1600582848e4f002c420471f8016507238ac00b23e11bfe00591308dcb002c959468580164782328c00b23c518fe005907c8c3f002c8c645fb801641e22f9c00b225d17c600591288bbb002c86f40278016009a03ac00b00e9100e2ee84031fb610247e844038822100a2eecd9f1b36101c6cc45cb849a27f22d9c1a529ae4ab430794ba89ab14b426a40098c660022001c6db000503a60a280e88b3b09cc46c457f866e2bc2085c02102150b1e34782c68aef15943cf45718c0a1eca2a7c00721b10cfe091833e83b30ef40ec41ef83de1d22152c52105490e2e309838a8a8b001c72f451f800e1bfa28ac00724f11266003939e8907001c9db42b7800e0ada15ec00705790ae600382b888cf001c342444b8a422582221c007275d0a561338294886b18049e844278ffe3f1a207c689269d10162f785f2876f) (q (ReplayFast.packedGroup 6 0x174c8f947218d120be413387212249268e02e805b061a0b8a34bd15f21063902107c697041d1de60d18778933f267c5bc8447177d267e222930a933729945878a52932f40c429a8f3c92ef25dc84f49939456272c4128a268b13168c2c4488785f20bd452947e1842e08da315c62b0fc11f4622b861308511dee27b85d38fbe21748a745d1a43a2daa11ac601049e085c11a45cda77a190404a83e517d1053e138814e893f221caa342c7961a296a134c269183a17342e8849f0ef60b1a2c4c5890fa2174a4c6d54305d901962ff806492c302e4aad45d58baa3fca3e7c9610f9d09fe110827f035d21f643e8f4692c325847f983651f7522de00387cb116d0a3e7988e4d051e3c2a11fc23f1e85007e28f801f11d9262677c8ebf030e386a2ddc5bb0b7201d24abc9571e850f661ec955e930b17942f5865481af035c86b49819c3e3bec0c38ec2927f144c288893e912322447f144058c2610124bcc271057125c67fd8f4306ca3f124b0c36306c23eaa43ec96110fa3a1a4b7c5e70bda1952071ced91e12038c747488991123cd24b0c1811d85255e77c81831c351c4e70f8ec3030a3d1a1e3c713078e122c2468e6e929739e481d49318042041a3c2c31b0f0a14cc2978de304763c4a471c47307da4fea448cfe10a623c8a294cf5d1e9d0c6e18d932b0a523c723c2c785063614c47cc823b1c5514a62978f1e8a4b14a4292852f0a623d023e5c0072769021606980848d37136424b45298a4a41142998f428a4b412c82385351e89037e34493c70d6502265d6807d0e021bf429488e30c221cbc1ce86c10cd6199429281951ebe09dc7ad86450ca63c8c34d87cb01be4ccc054808702aa02242468e4e84ef09dc44848e3850a14a23cfc4470a221e7a43ac87511c50e3e28884d9071d21be4379036924b3d1c8268531209d14a6294835b0d3524861b090870d6924561ad902091c740cc79d8535205d22464488f5e913701c45d3487590ea14c4299902c912341ac29a906e911354fc1af8f1a84ef222413b8f5a911314c42999068910b0fb43ec90d090eb3ce42978f3690df3cf42989034837709d40dd4869807610442038c4a8ae3141c2b846638d12099c331908a8ae311c42b8474d9daa1d3478147b381a61eca410c885003e03bc43a47a990d23c823bbc3e307be1952376c03b07920ef46b546b985ea0be452746a993060e1c498469b832a3d1a33ac1951ebd16fe71a81831e0514160ca850522a5132e0ca85131c7510b65cc8387180110169c486548757068c3f54023804618e4158c5bf1f1613aa0d4cf5f1daa061471a411990de37f207ec7a50755021e1b987770d71008ea4c80870c7215842af85bd270a03f449080230996355207ec0870cee157c3378639104219a433a81a9173e52649c287010ac216f437787e501fa05b434d84cb163103f6a4c803b070218e407e83df08d613ac04c813d028603e207ec5610c72157c2de8914810f18e404386c508ea1c0422582b10a4243bc3a2892502ba15dc1aa4087a51218e438081190d3e1b0c410842d124a1c0c07e834d0dae1bb40b680f7110a007c20286a9010e10a43758eed2a26238c44890488ddb18e438186d710421c04361892501fa05dc44d9371059204f4a5e8888823318e4380869f0d86208437786ed124a1c0c5cf80fd069a1b5c354817702324dc43d441198d3e1b0c09e8118913752643618b470dd602a4164442d8c72248208cc42d02310b1633d82c4809f0efc02741eb9c2e3cf20f4c1e903d5105e283841686e705341b945c98a16172206ac0d527c1174e300892a87e717fc2e9410b8692042a060c6a1113502de06080b686ff0fcc1bf493d8272461a093c583131102fe3128ee4817719fc09340b5817602d2008c3650021013e05f804e8e6717d439949379f520a3c7b642038406263c287896e87ab0f541da49258daa1c0a48ece0b051e37a2488c91120d636cc204905a8f971f2c79949159ae2347431d8d8488ab44748908454911341244448fc8922324446d784071b612446206841120ad243ea08925105c92436a6e835c9213089c1158d8a83d747ac0f5890384ea0ada47ece731cd60a2c72a412b825639aa47dc1b100ad238e1f1940d0b79232e5a083351519230e90c81768d571aac7b148bd97b20fb4605444d8bfa448c226489fa3724c9a449ce13030a3ada431c863113d220639482bc88ff0ddc23f486391c639641458e5090a7218c440481590a6060c40a48539ba606046e4478f9dee38640c38ebc89634dc40bb43db917a05da119c8c30f1e08cc429406180c23f1a08ec6190851014e31c94c509c215342a8883d118e232c1308053028601d41f194a1023a05ac90c886d2aea3d5c31d8f62823b528431c8261015a12c2029c4e1118e20f44658053027a01d41ed86f50aa21534a62949502360474449801b01e623ec04e81790cf2120c1a848fb80a65254270855102ed014e4658053243213844658639118e09842a894c511eb09544364811863e0d52355c8111c71014e2708551298a18e40bb93711196231c13086ab00a61ea63d486b88d5713842a894c50c724dc446588c704c215342584085810a02720d5c355044a09ec0d546798bc617bc21142b585721aac15a40f98cf219dc07c48ed8e520ae2471c89f05220a347b248d99e423cec1af8f3091a7) (ReplayFast.packedGroup 6 0x468203dc00500aa051c00594bc80ab00fc4dd8761007e002c002803b0702044201fc00b00aa00fc00281470bd2178c27591870eed00fe2798d8103f600140a3803b0702157c27583df0cf235bc01f83b7088e10fc5e940558016025a017c1392745002e0028551005e002c3b080050076178c3348055091626ec626817102c6104436c8557197235141e083390a1e2ca202ac00502de26ea017c0050a9635fa005c00500760e042a98678800b00ec1c0855f0ac2159402a805d008e01244d5800516e6335c4ca81c51729001602a89ab00b6017402f800b00760e042af85e30ac215940178983000a14c495684eb13560124023803b0abe158467293370ad22652002c055001604bc002849d128500be02a89ab008a010c0cf4005935601243768045000a011c01c803b005e328c67e8d671b0204940fa83710b0a03f43844055801600ec1c0807b01b619e41ef945b01b600ec1c0809900f619e41ef838300aa002c2f1866902424a44275859b029204f43ff80f90ec605b436c87291455048601d929117f6039e2488c9281b7015400580db01bb04b403e40db80aa01ec005949925222fec66b80db17ee35ca06dc53300f90156669805500f6002c01d84e129324a4424e8bfb00fa037403a875b07be359c6b78d7f00820dc45a38ca3024a039c020803b1b020f240178381087e10240ec8c4f0f4a1c240fe81f901b634642d98ce681cf00ec6c08cd300aa0e042f18565255a00ec1e4802f07022b44673838903f21e3206ec03b17f636041e4802f0ac215940908143029204f46488d37194603740ff839f05820b0c0f38cfc80f7002c01d83810bc619a403d807d02660e0c07385130a0e26eca10916d038e05d436c41c78abe1584209859f180904ce005807b00fa039c096c5110076157c2b085070ec204b2073c00b012f2a6c6ba407b80f600ec51a8d8080f7071c005943100f9002e33786770016039c03b8541012d01de01d855f025e01ec22b80770a2e0e1c37c899c80f704bc4d582af00f628e2097c5c11356012402380450ac2360467e8d670a3226c2073c00b0cde19dc0458543012f1f9441e408b80760e0433c8049008a17044d98519011601de02489ab0b8226cc02385611272134c99b400b80760e042af85e30ac219a400586d90df216f403b85470a9a35fc6c289bb012e276c01f4097937600ec245841102ea313203bc00b0cd21be42f186d900ee150c04b80e700760e0433c803f080e21a424881751919039e2b0855f0b7a361203bc03b001615842af86690df216f42f186d900ee28d401d83810cf200fc045c48b026501de01d83810cf215842af85bd1ade360449f803f081205d4627400b80161534045400b811615842b183d50116002c2a18cd4807f15842af88a31756167c5d8400b807e039c01d800b080e35c2005c5e30bd2002c2f78677007e13f4073803b070219e46c2849f0caa157c2b0807715f2338c5fa856916ea2ea2096c42d0b3e2e5a03bc03b070219e4073800b007e36142f185e90bde19dc27e849f0caa26f431c8055236e14b401789ff0f7e2be41cd81910e3100fe2a1808a8017022c2a18cd516a6022c1f1849b040e07b403785610abe16f41088543054218e4073852d007e278433b89b7007619bc27384cd161612441208175001621a403b812f007600bc22887bf0f7a1c6439181312962310a073c08b012f150c6bf408b8116025c2a3803b091635e204bc08b012e00ec2f485e30aaa04b460d83d70caa26ec07384c90076122c10940e7983601c40734213994206140c08c71243632e20cfcca7030a31da096c03b0116132404b819f0bc617a429686390116084c32a803b15f201542458d6d1af63594672840706e215a409649ff880e1142109c03b0abe1584a3082130993122c66842138076122c68a836306ca35141098d30833f26ec0454133880e35b2045c08b0a8e35fa045ccd300760e0433c85550266306c0368071033e022c65180e781ce0b720cfccd3147e48646398185194603bc16e41338aaa334c6ba81330076015404b86f7005e17a42f18d67127e13243c082c113fe360432a8af917ea339c0cf8cfc93ff157c2b094611a320d9469b8213284e27fc6a344c98ec219bc33b84c90a5528fe6698cbb2266060c639449f8abe158424f83b70a2e143c5cb4a39807628d62458d7a811706040c28cbb011631ca49fc03b1aea123c64842af8b8226ac02480450abe15844b48999134e167c157421384264cfa354c5c10092011401d855f13661aa449f8518945700ec2488c86940f0cdc53249bb937600ea4ffc22719cd278601d83bd078a358a4edc175070526f65fa803e9377122c2488c8e936f015466780c5198526ce01d855f124e0e1c4b24729868a4d6a235c05f00b211aa044c4e1011115e600380470af21ca415b49b18b0a259a4c1c9830b3e261a4d5c05f00ba126a4c6c6a121d1233e84488cf0449023e04785f685cf263417347858f0a0182011c02300a5265e35382e887c30f8488c81ca8ed71a249e386b4825b0f143b58450825704b4098812a825b3cc40968e4c8c3f4e44214861f066112e64cb9034895f12e425747b79e3e1abc792428b8f6e394c1458e64841b08340e148838b4616a451c487384aa21ca0d9c883036526a681a84a11d75269617a8a50910714b444192bc8ba7))))) (q (q (q (ReplayFast.packedGroup 6 0x120e0ca8888819f05e40be80cf033511760ca83411c210dee10b837a816b188405a912c85bb03bc91f40c785ba1304063444d9c1a403c218900a876b0ed4809433b8676373221bc5352025093e14b8a5c817f085c12780be886b08cc18f8eb881a303449f0404f9cfe3624740804f1b7910b60a983ed0ec910ae7868deb030a3a6a20ec2f105fa0da220cd54f26424be21efc3df1679105e02291d6882718d4a014409913e2d121e4c4370f7234ba05ac3f301690dee3008255058b1d643fe83c8852b16c48d99411048d07de0a98471159106e6598893b0ea62e6a0a3c2c500f607dc0dc9531052a09e40a3429595b6134c8294147837254c403d869303ee447442f90a710b61ff412a83d10b36228c3528147000e0a541a0888e828f0d3436086d90bc2179c414832f02aa16441bd8146858b01ec34981f7223a21643f48abc852b29ec2d483d0843f243419641f7837201ec0fb834d0c221a4c36c839d0df219ac336807d0e76135c37088590fd2087c8468a76843f1a4c37088590f9211cc2839281082e12540c7877483ef1a4c37088590fd207dc4fd8a7e83ef1a4c49d875317361b842398857226a1dcc0a6929709ed06e60dc81f7069e01ec349821f052a106c77485f90c221b8410c83371756216442b90a10626098c2b6429583ee0a5416283898c22106a162c2a717350a560fb841b1dd217842f2861100f61a4c5d586e110b2215c8509283029a140c338859f075a2ec2118c34f0f41087e0dc821f00f611bc349911d10be429c42b90a110b21f4c42d87fd0eb20cdc12a80b506ce1abc254421f80f61a4c88e885b0ffa0f420fbc07b043e08c414a8a7e816b18843008337043201dc12a9283086a0d9c320836b03ee0f3409880b4852b1a4c88e88590fd2216c3ac81b50b3616a453d8fb3222e271419988fa8463087c11886f914f108c610f807b25f221643e984d7161a29343fa8a7d041e29ca10fc07b066a16da0dcc07b0d261b6c97c88590fd2087c52f8007069e06e4397421f858a422a0dccee90df20b145969053166101ee0dc8b9100f6087c5c986f9171e1884a0c885b0ffa08c453a8ee9263a2e2a118c1b9172201ec37c8b8f043e2e4ca0c88590fd21dc434482f91b3a103c2cd8b8b222e54c40d88295164d087e03d8413037306e41188b9300f6087c37b8b8e843f0e2453a82f9043e27f21c4cb790bfa249c3a48eeb170d08c634490050c5e27f2078c11f01e20e2203dcb8900f608c45c98195092639145c843e3866e0f8a0dcc6c9037108c65c4819513fa08c48578b9080f72e2403d8b91032a42bc4fe44078c42095430082190dbe4dbc40d87890a66190203dca7500f62e4c11889fc80f70be45c4892700f62c9c3a984d5170d01ee26c807a84631bcc5c78b8908121064203835304622b5220cc409171e18941288b8906660d345c8899f089910265c78b89164e06e43218a75069e2e3c593805304a20cdc12d84d91f6d08c62c48b8d0c6e1a7417a8251032a0db46d6879483732c9c4fe8b9103722e2c30183390d9a1a04426884f17261ff438794ff171e1bdc51e8b888383144c29c41b993fa2c9c2e581b9182629d20dccb910ace2c9c19c821d050649543058855215e213442288510382020c3ac90c3214e1c941188b4506ce1d0c0fb826b0371101e2048407066e2c9c7d68345172210463798002880f10645c786f71712065479a8411080d106636d8053203a000454d441185de063c37986f717222e2406b90d7203643141b4901d0f2214bc507440994ea10240ca84111711104e37a8b9088231bdc12d85cb1381102653a840906823cd2204ca75068229d417c8fe9289a4ccc0748145293a177437b9023013e2e3c2d18b8c880f3fa424c82f527ee263456a408fa4d6023a1f1c1950f110f8634492f92642464a1ecc6330b6230821ebc2550b0e15bc21f824d14290f5653d83f315650f2621a81b101750f061e0859f0b5229021e0c88314750ede20e841902910ed6250900a873f19b4172439b800e53ba1c4c78127da0ae21c1d04d207e123c73e43758692147a191c7fb0fbe2174a0c42eb84aa1d02162c4d3164d0b0e8cb9418855f26a4815413388ea117435393eb098e0ed408a8132800b00141f0408f800a023a150c005095d0a6e00294a284fb001445b4241800a1f2a11fc0051041084e00287b284230014a524207800a22ea0fdc0050f5502f600280bc83f3001413e41f5800a0dd2048c005012107b60028c1883cf001428a40f7800a03da0ecc005293d071e0028482833f001498c415f800a0baa054c005015103ae00280ea829300142fb4147800a19f209cd13d17b104ce0ef8734825f255c409823e825b18ec1b641258c1e3412090c0050d861ba4191411181de49049f5811a81fb18b43138a1281f32b7c5868b3081cf39a435586af01bb23ac7ad40db8bd60fec395859281330be44d24097866a1c82045c14d130101ee19a866280ef0cdc0af40558ce20b1201fc41907b100ee283829a801717fc3d740058016017c02d803f09d6002c00285e30cd204bc01d86d902e226ea01dc00b025e00fc002803b07021aa4101838302ca45b201fc0050aa2002c03b808a8017001401d83810bde178c334800b007e01ec02a86d916e205c421580dd01cd01560028055028e002ca338761007e002c01d83810cf2) (ReplayFast.packedGroup 6 0xe945b4403992b61be44aa400f809e000489e88590fd21a44359804f0096152c02d805d001e0c2c2cd804f0096000489e885f214e152c2a1804301be00e405b880281bf01240238045032214a409483cb1d2900e600082c10a5a012c2a1854b009e02e40b880df0b4e1694007859b050644f442f90a710b61ee43138049008e00e402180450e321c5c38d87bf0e9e1cc439b8189067e06840c285291bf20db46da82a91212089c0b480e28343068421c843b07ce11420d0c007008e010c02f85851bda37c462f8df51be6122c22881d91bde0ff49314189808e010c02281890b0a3a742188dc08313202431386bb0ab6012402180450b163b246e38ecb08a210bc053840b03aa0684406400f8092011c0218045001e10ac0c485851d59037e43386f910c902960b880b90096013c000913d10b21fa4348854b00b60124021805d01be256c464830d05f23674052800f031301240238043008a10ac0c285851c11037e2c1801700ba1be446282f9245e037c4cc4171809e000489e885b025b1ff42d183d081bf185406f41278836005c02e80df8cfe0e6205cc04f0002107c89e404f809e02e40008049008e25442ab8a1f0b3623544029321298d02e6027895104ae257405c80150026005c00c87d70d120124023941910b21fa406f895b0c32114c4538d9d0b3616a448f8597129e23543328fb30666341206fd41910b61ff400b805d12b6248c2ff80df0b3616a44a78ee9074d037e49588788173095c8aa404f809602e459789b5229e215c385804f01be49544d740df802e017437c89a70b52265430a867f1dd20e62027d14f10b21fa442d87fd0d12367445f804f135e1be4229841b134e24e42fc8d02809f453c42c87e90d12013c35840b98096152c2a18049008e095c093859b01721be42ab86330b621664339812d0d0e0004316914f01be216442b82f905ea1c2c472889923aa180c199856c825b26fc47b862d05ea037a05cc04b0a96016402e854304ae1bec093805f0b8e098402d8ee9061a54c405c835b05c502e61ab888b01720be417a88988173012402180b8824f095c02d80590092011c021805d123e165c2ca8a1f0616097c33285e10df61b641a68357111625c476f88770d5e02e67fb84311c0d029602d80490086011402e828305f20c347578ead0862370a027c68909a6423c4b3851b12e5012e0258b2f0096013c0218045025a256c4a68315010e029447f815d1292142c0d440a5808a010c043894d002a004c18781610896251c021804904ae25444308047008a21e40ca8f571d323c547a98de703a2073c1df83a30172029484e404b809e012c0b881270092010c2878a2282e3049c0248043008a26fc19d847103120aec0b8896a8577010c024804506760fb420b85510576453c0c087d883130b844c7417187da01240218045224e11cc42b913509ee0dcc0c38551105d012e027804b12fa049c0ed818912d6016c024804300be139c0b841898092011423a8243099a246458786a711ed012e02781270092010c02585131445012e03e804f024e012c4bf8043009201140c48551098a15cc269895e8313010c022801500260aec043833d02c2387c18f81eb0aaa133c344892080970004021804500961544043814d02ba1e0c0c4404b8092010c511801900be15542b9848b091a012c79f8395072205bc30b8acc824f010c024805b0072017c4ae895b10c2049c4a68393129213444a384e709a6106483790691c66418417d82fd0a2e0efc4b044d18086011420b93df0aa2248c28b81a8872722d44ae412792b62574296805b0086011402f812709c6251c1c984d111d5049e296805b00be13ac20b404f809e010c023855f024e1bcc4c8895d0ac2193c28f85630aca3e6c717823b1129159602d804300ba10fc218894508a6233418682f91c19158e024895d00b6017482e843f128a114c466830d05f2402a2b0c04912ba1844023801700ba287c4da85610b3e268433f857b0ac6417421f8b611289158e02380430b0a37dc2188f9a8ac3012402190671c7210c48364127825a25744a6804912aa095c4a885a300b6016402e805f1046011c093884708a6229c18682f92031157e02786db025a1c044a6805b0092011c02f84eb0d1213647ce9061252a23542ab8951227a16149f2412d85c201f2027c05900ba1be437a804f099e15441308001025a18b415d851f06ca1daa28fc0490086110628f8fd4825b016402e82610086011447a8954809f14b42aa818f009201142628043009e25a44b689470d124be419d885910be1fa4853812d272e38bc4b281871f66059c77e412d888201ec22988ad05f204b46ce404f809e010c02480150026005c00c87d702e3134c2b9404f831e013c4ae817106660d3c6fc82f9114d05c602480451f660abca75894e809f01640248043008a017402f8a230ae60cec250905d0882013c7d985c720ce18ec12f8fd4809f0124021817302e2123402745578092011c31994c08a83010c02282c903e6021a29cc62315c914ce0bd8a2902fd14c67998eb103023bca28fce0308623f7204fc5b1013d034e069809c8a3318d40f645158e7e38521e4c62d014e0f22279c8ef241505f63c0817c89931b4c8b98845106d12be0a6878289531884300825504321b7c19b80771036173224fd2832146453a24dc1951a15)) (q (ReplayFast.packedGroup 6 0x1c9a028c00f0e3d013e00786fe8093003c3724047801e1a12022c00f0ca1010e00785f2804f003c0134039801e01d2004c00f0dee002437786e703ce1c542918017801e0d242ce4009801e1bdc13980070c6a1b0c209801700720024630938b21ae010c328807d00923ec4023804480934a441694045801e104c004801703ce010c13986c3000e11e431a86130ca205242f986f700fa318405490d7007201142cc91d9035e0a84066864f054612e443680dd009214d416b40498456363a022c273000e47ac0ee8044808718d400b86f10d86104c00486f70072010a022c3492675010e3098c6121ae02a402181e7000e011407b8432808f057c13b4043864a021a004c039002e18d437886f70d8600240f380070c26023c1ba80eb008a0c940218377020a17c49d18086808b184c0f6837d0291010e0078273000e088c110831d004e03ac15c4009801e00e400b863503ce104c37b8273000e184c361865108ee05241fb804300120ebc1ca843306920dd40b48579084a19348ec404380fa0dd40218fb1098a01b403883d3033609da021c00f04e6001c3288143016210cc0b483df084900e600b86350de2079c209878101e601441ba401f886e403a00bc6e9257e1bdc34f807d09c2005c37486130bea10a413b81652535005e00786e90ce21bdc22d8017257e17d411184fd2536059c0b190d7003d005e37b86e90d3e1384009c92500f900461d58536801f00440078547002e010c0228013010d00660698176802b18642544011802e016c00793a30086011404380110032005c02d800f27464bac00886db00b60054027810702ee2aec1dc40198d2a004200bc039008e005c0248019009f013c0074049802e011c01c8049117222740ae8507116501260248017008e004436d800f00b6016402e805f08d20c34031815d069a4e8c29386530f9d018e00888ff0d12453c17c885900971fa41f8401980960062024c039008e0124025c15d0405012600b80470072006648d8918802f011c0258049029a018c941918510be004489e801700ba070c36d800f0032193445f9117288651aa031c047001e0124027c4530836192423540498022053401c80470f06263c19b9283080e46144dc885f227a26bc2ab8b0d11ed011e007804f008e1be402e805b00c60c342a98049008a1534262804301ba39a417c84d31159018e007805900be114c2324047809e00e40078063008e01fc4b540478a1e003c023807f8a9a105a023c14d0022257c0ae804680c7018c0ae814d002201fc0528c2d12910296008912710b61ff4052800f087a173c1f683e71252115c4ba87ad10f50296008912710ae44d4007843d280a0f2443d407f92fa238c4ad4063809e003c021804500fe1c4c5f2806280ff004436d835a80c7012402290431d861284826404792021e0c4b540398072003c02d80590e72004436d8043008a011c0ae835b11d1011e01c8047009f151c0074047a5d6004201cc043008a06a4009c00f00b601642a9819a80230004008800f002626d438080198092011c3268a1e802700444c8800f0dfa1c0432680170032017402f80131342445c90e81c308a60e42009c68b0b3e19649d5894508a62332008c0110002012c37b86f3001e191402c8013002e017c01c8463044a07b201cc05b00b20054009819b02c21502008c6c3001e016c00b805d0022013c0318273069200e4364804b0c92194c322864d06160e6c956834900b601640cd800f0032017c1598391076e09140bd8203064a109a01cc011001e016402f846900b601640cd8257008e0174379898f11ee00e418582f5032a3c32031c01104ae003c02d8049008e010c022805d0096194c379830300fe26bc47b88c900722234a8c82651f0e3a6c7c88cef0d32018c23684a30dde1ba43f2896a80ff012c00880a5031e02dc008805d00b60c0c3798043008a15040ae807f05e6279205bc19511c10296007804b00221bcc12b843d016e01fc052834311c2237c305853a816f016c02c815d03361502052c07f0686182c996884d21fe029429d89730c5621ea052c9870c5621fa03fc8b91166229c32e886a809f0114021800f0aa6151c02e86f704ae017c2e2801100b60c2c2a680e68097003c02c805f08d100e644689af03a623da008c6a106a6012a007c00f00721b2400886fc809709e474b40118072003c025801100b601640cd852100861b9c37786c3008a017c02784e905c60b240ae852512c6241c13488e08023012c01c800f0dde1b9c008404f80b60174185830d00fe0902008c05b00b2066c02380150026010c022805d05920584027825906420c9c51282ed0616120c023804310fe0044444404f8026005402d80590336010c02282c902c2017495f830d134602940278d1b13c9029602e805b061a010c022888713c9013e02d80590336010c022850b11d100e6007804b00721bf44c7805b00b21bbc0cd81950092010c76f895a8073003c01c86f303b500e6007803928da017402c826104aa01f402d805903360c6a01cc05b00b2005400c805d00be262c38082571046269c27580390c32114c093830d118a041c1ca82be807324ec00c805f07221fb490e8998801f02e40b88039014a013c000913d10b21f4c00b805d001e0bbc17a80b70df20d3c77488f1038a130a05bc047008a23dc138899712d6) (q (ReplayFast.packedGroup 6 0xe1c3028307062240a2084c419169a0bbc084907a83032ac42ac86890d7e07dc550818115162a54368914e83ef1b840fb885683034f7c54580b314fd054634486c1066e2aac550815109b6176c54a846d22ee4f8c2bb83f900a1054619b8aab15422304344826304d607d454a84190dc20bec42c885710be1f4c3f490a1214e2da45a681b524f60f0c0c0815106d6094c1d08a8a83eb1a9c0fa42d79fe61bbc7f442d58c4a188c4e342d385de0ccc1b0888883ab0d240b181d485973ca477781831c0d0b0e1da8eb0857f01a408342bb9dde186c79442b380d246aa155c78102ee4dc47798e0d03063cca128c70b265907561398420827f2a6c2838689047e11c426a826303460bbc15c87c50555048605e81d48017002c5898121162a0afc0058b1305862c240908b150c22106c22e8a568243094457f82d316120b2c090800b162604fc57a825109662bfa128c1211596002c589815304a22c5c37b8b090a160ce4264425182422b2c0058b1305861724584412180162c4c0908aff04a22c5c16182b284a3002c58986f7169e2c22090c121027e2bd423a82bb162e1a7c0f3825085670acc584412185a62c24364813f15ea002c5899361108a420409092f9162d048623a86350d3e148427a846703ea048402742d380162c4c37b82bb162d0b2e1598b1684a30d0c52b413f827e065409f82511a6a2c52128c00b1626094415fc6f3162d09460058b130c22106417c841b14ad04fe584800b16260b0c37b8b168017002c58482bf0001002e09f8b1513be094431282bf162e18e412d821705962b2c054834d15fe1f9c005834115b6114c52b42cb832a14b414483e314ae1e5c229870f15b62a6c22385110a7d04fe2968639027d0afe16582bf08a62b6c1f98acb064602a457f42cba5f2217c8538a5705f209541a08366857f0afc58a42c385861a2457f86f9211e2c52161c2bb0df22c5215fc5fd05762bfc7758ae885770afc0a682bb0f062b2a15fc2bb15960acc58493e315d22bd431686930c161e2a15dc2b31612090c5748af50c5a2812159cae905662bfc30590aa85672ba41598acb0a5a1b6c0ae84f315762b6a159c2bb05662b6a15dc52d0db6172457f84af15750ace2798ae8839f0cc40b683288247048c15440478d8e073c139832f21da07e40d78159008d0ab617f830100710aa601e802b14850a86344851108e22d6c8ff4297941a2f3410d8a848523254c7ba82911fe108ee7308e57047636ea145c55127090a1681b8e83051a4052134c8972895098616e878102fd05060a0900283b307641ae413984c2216c89e813917e109868d788090f7630948a28bb28273449c09c425f96f63afa12cc1d501e1095e35285b50949091654d83188483001c0ec897882bf0cdc0af423f8d7a15c211ec28b0ecd0816332839e83c70b4410283090042078a112c8071c8d088e14d8354843b453c87e8ac08167086419b80b28423029c1288623088a14e440d875d0f6a443c9494203800201f410184ed0a4e19d49448a9b20dd080e283807c830b2094608412d833e1a9c2368a1b0091007e11e801e81cb088c0ac832c80a714248fc88188007000c4f5806513de1a3402989f901ca270c843908c81cb014c4fc806513de000c4f580e5092627da072c4d70995014e02980e500ca27bc0ca80031a6a27aa029c06513de065400189eb09ae27d412d825500a63c7c4f4918f030902ee03280bb13dd019659789f900ca41644fb4065800627ac26980650d1a114c77486f913ce27c44f989f480cb000400189eb13860be420c4003842227dc03289f900061bd44f7400380ca27e410889f7025a080c32b8002840714b454d821113ee01944fc812d13ea270c41289f105f2180434f8cff050e18dc610859b0d6e20ec3fe863d13d104b603289f90422039637989f6817727b475a89e880cb27a403289ef0d1202ec07289ec817701944f7914f10b21fa434483f115e60be44eb80bd1385019603282110df227da032c0650176216c10140bb93ea04b414340658db61c044f489f5042227dc101885b10b246bc3fe87710fd2019405d89ec80cb1a8c101885b13d227d49ef917713ce17ac03240bb8c421a24915850d146e279c22989f113863ecc30082550682422c17c80bb091a4b8a108c21113ea08744f7851309b21b2c4f4421d800208442eb89f4842308744f3821113de1bdc4fc87470c12170a10ec21113de1bdc4fc868927be423c4f6421184222d3c4f64211842227e4364821d24163e8c4f3421d88ea1b0c42588510fd2429c57989d7039e270c39490968423080c42b870b0559080e8a789e883f30b2c26141dd95362c0a0edc5070a2229da0eac271000e528410882d50571007e00f8f3283a30a5c58341cf8d4e09020e2c1471771070e94480e9202106861a082f905850626199837a830b11147ec4171a2ca03a478f4161869e15b20afc3e7014e18c410e86bf049a183456084090ebe197c1834143883e4572099c4e104ed04a61a69306801f003c0994089801e0222093c00f0c3d03de00785ba81d7003c11f40e7801e5482071c00f11d9037e007888081a7003c41640cd801e17ea05cc00f09c902de00781f88163003c3a440a9801e1d4a052c00f071901fe00783dc80eb003c3a54063801e100202fc00f0e890176007873280b7003c1424059801e) (ReplayFast.packedGroup 6 0x14f2050c00b02e23cbc8c48fa6812f00dc1a0825506dd00de141800b032a00dc0748b9f012e02842838f58812f025c050c00b1535025e03b80370506002c5cf81950de605c41448097001a54c45aa409781520934001403780ee1bcc14182f9032a002c54d80970a0e14441a082890372186405092891fde0d340b980370177463c56640a18682002c7978f2709c20d347d18036812f002c0e18f3080ef06541a080770506002c1a68a9b012e4a2417c80e91fdd025e0058a9b05060be400580971e4d01de0ca82f908ba002c1448a9b068201dc3c98368812f2e7c79c407786820be43b887e900ee422c35b83810cb6166c96385d0812b0cd40a985de80ef0a0c3d187e92132422c5b586870d160a1c03ac00b0cfe0a54380400d80ee003405d8b590de601d2006c00d012a086c51340958016003403e81b706820be43448a9b07e220ec41a91af0ede426414e84911a490036005807d001602540068c0705f206141a081b717fe30340ef81cb069a3dc407481951e0d003635083530de609e4005834d025253343e6940f02b205544c982eb04b61bac4508027012e03a45cf944d2666539c90c800d05ce16441d88522801b002c00681e321221e1204bc0c121f2218a04ac09503a21bbc1828887069a1bcc04b825b2a7d025e379800b1bf63684443830505d63e8204ac887060a0d341a08ff280ef01dc1498683012e28bc379899280ef0c3c0a88a9c80eb29945a8882516a9015e12e881c8017002c000404d83220bdc1b44015a7c6146c03a81f4801700541a68015009a2cbc03b86f9001601341828b2f00ae0be41a08ec080af096c52c887305ea025200ac00b00ae013434486bb0df22b3c17a80150ab2028405f830514da485c244834103e2121c7f840bf8df2002c02680a1000e52cc07c8057159e4be442c87e9016a2d5401f8abd169102d6344925a8143015c37c804d00162b3c00a86d708360ccc53680350eda4204402401580ae1be4026800b159e2d9c30a867f1f660ccc00a8a6d1a0a0c5a00ac0570df2002c7748b668017015c02686f9165e188400582f529b212f4a46840f10b60ccc3fe8fb32192028400a84530401028617a825504b601dc182809586ba3e8203bc35d1f11002e12a8057009a50649ce885f0016429c30a8fb306660d9c17c95310836292a02bc04d161e086402b862104aa50649ce885b001606047d94057961e013437c810c809b013402b4065866e1a2436e885721424a0c42d90ff049a4c9c0c1869680af01dc37c80570d12019410d8e4114da216c31782170d762cfc774845316ce2004598404d80ae1be4026407780ae1be403b8689012a02844e882f9068254c451d86e1036e216c42c91af0ee21fa484c829d091e422a050c0950d12086c720885b21fe2b04545409584f21a241c2839d06963e242f085f90c3202542ac92f910b6110c2cd80a11762163c5208217046e02a460440a18d4a164c05081f8812b28ec611870d0d4a073405085990b26543415b407784f2015c34486f90ab6189c03b8385073a0d2c2fc86190dba216c05480b50886025451d40b58ab6160c2cf83c1012b2eac3f08c0280ef096ca9886270b061a242de80770dba216c42c8095235e1fa47f28d9d1562181c4a088d6812b093443993ab147501de2c183c104362f7a02bc0571f660d3402b8fb304aa1884a0c885b0302062410c806480af180434481a104e2015c2d483d102c2207a02bc0570342001c30082550c421a2435d81bb2832115442d885710be168c3ac87fd2142429c864843d017e01dc19b821904ba02d404a83e5023a24d205fc7590c022cb414394b300ca1a9419980bf046a02549c441bb87e6506442d87fd1aa22cea02bc1a1000e180412a86210d1214b41a594b328324e7422a885b10b2217c2d685ab0ffa1fa485390c900ae0db406180a905e206ec6a88323178906ee5018933126a0874aad40578c421be40d0941910b61ff4864875904aa180434484550b364e7412d8007069652cc3b9827105de0ae426181b100ae0d840b187b70a863c8a02bcfb900ae08bc2068a02834309549ce81a1139e087454441a184aa068200aca69002a0f5205dc21b017506063008333058905f697894a102ed05465a894d30f0e43fc5138ac1178900de01b8b5482130d0450340f5a32e1b8206fc6fb165e1c0a05ec0bd007d024e104890e80eb19ec13d80f500e9023e130817c807f023c2a9854d22ee146ca798109165e090c1ac803f0f020e0a047c51b011e024c2aa910b21dd024e28d82dd21dd023e0478093165e1bec05483588127023c37b824306b1023e047851b22ee4f8ca79809302c6037c0a881670a3617d42f280e3204206049948a0106521ca20c0c4dd01a505469f1851b02c645dc2f2824300be059c0dd90210e52154450040dfa5160c14105816701bd023e28d86c522ee17942f5808f0e25042628d8475143213149818554809b0cdc59786fb00020134555810908a62e6c0598bc882132cbc37d804d08362cbc37d86d70c2a18642f28b0f021a013405e8001038a02cc084814d0a0614045df8bd3289e468c2a182ce82132a9c941404d8002121459786fb00022c3c08681510cca19b433f86d5030201341538aa0809b2ac42ac8b0f021a1afc1878a8b0efe453c42c88570fa6042454a93df22ee146c53f804d07ca)))) (q (q (ReplayFast.packedGroup 6 0x2a8a06fc00b156d033e0058b828193002c50440c380162b82060c00b176502fe0058bd48177002c5f740a98016119a050c0a1015240f42468e768153123c2458e7a8143252c8254097a0ee529c0d74089a03e406c297901c81074cd4a5089788103002cac3407784f6239a03ac2c3098a01ea033c00b00ce01f454d807514de292c3948c29246a4d8203ac00b00ce01f4587884314b5019e03a8b2f00cd01d603a8a4b00ee20e45314077801601d45378689211e266c01f807d1536132a03ac00b0d122c341638075211e266c01f8a550a26182c95a407580160b1c586814314a1019e5388b0f14b9014e14888fc808310d4474403ba622381a018c00b0239008e00583508023002c06f400d801a00446cb82271b210046116822b1ed100367bb8faf045236aa005c03108a60034005807d00ee004403a820280232a6c283847109aa174c344823f0ef2068c00881310f8a20cc06180a10f3612548c983c501c204040ff8731114a1c6a006c00b00fa00c4006802308a600ec03b8a9b154a1a240208a9d0e02272c72088590fd2014c46b8a9e80a7008c03b8aa50d12160c1f0870d0b3607345544041801a00c4229800b00fa00ec0118077154a1a2454888b1115e2a6ca988a6502121c0410c80bf153e189c89e86df26de1dac42b87c51066107417d90a123261fdc2cd85a50cc209b490e83810d360404398850504a61c6a01dc6f3004601dc2298aa10c022a1410889ca806300ec005807d0062008c03b8a7703b62a1428a89ca8077025c01d84710a1a0fa427791510fd6002c54d850d23ed00ee01d80770082002c03e834f027e002c03e8053166a1bcc59887571649014e00581dd00f90106005807d03ba297a01dc077001601f401d800b1536065418c8a728077002c03e850704e6001c1a6800b00fa106c2ec8e291f121844377835303aa096c2b787a910162242006c077001a00c61a78007001601d4397400d806200ec011800d08222a02006c0970062135c029800c8077025c018800d0c3200ec33f84d70a0e1ab43f78e9e8077114c04b803100762acc02086f31561010626b868d0c72010440f87e900ce09a435840678c6e1a741d6404184aa180429c8a888077025c018800d08e600ec34684d700ce0204407883510661f1c3e0934b094e0ef41b88cff07521e9c396833f0a0e399a01dc09700620034101860708e6156426b86f308a61af454583ed0c522ad401d910513a100ee26b868d0faa20ec4bb84a4801b00ec011800d0082002c380807580461042020c02300161bcc2498aa4801b0a0c006403b8046104403b80231dd22a92018c075008219fc30a80970d261274011800b00ee00c40a394b32a620ccc97c88590f921f4c3f48b69169a00ec1f881b5031a299417d82fd07860aa4129850480630ff403b867f0c2a008c150879f03b61ab45508859006244f454f40759dd20106020800b046101060948077012e010403a84d70d264a540118a6515422a74529821902121b8442c88570fa61fa4850909f11ae0c4c2cd8a9f0cc2095a03ac09709ae1a4c2838d248083135c34986db093a002c1a6846f0112063c02085070ef1010601189cb043a2a1201ec041007a12aa02bc8892a7e0b4c1b28fae806f15ec2c085b92abd00c633f86150181008e005807d006e1bcc01180371f46002c2708023006e00c403b80a91f4601d426b819500ae24bc85486ef1e86059405d407591522a545418a631156020a02bc023006e00c403b84d7032a3e8c02b8f43209a05cc05d405784b621cc3778fe0806f008c0058abb029a02a40188077006e015c543849f155900de01b92f910ae4284344819500ee008c0058abb029a02a4018928314c2062c0014037832a01dc011800b15760534054803114e213c44ea402380ee008c3798031015204b401b8a7114c20e3c52f4037806e29cc540821d138900de0058037151e1a2454d85111a4900de30682190d7e0654005843f01660f9c1278a9b0a7a1fc43d88b77082a2ae455986a500e9008e0548031004601dc5458a6d14fe057c4e84023815200c401b80570046298452f85ff0422000a02bc00b00ee299a01bc0370062002c35f83370432095430080c900ee2a1c53c862316860f9c02b40c9821a0f8c13387950ffa0b5486440378062002c03b81b280630e24018841b0bca13f423a86710a02178402f82750016114c23094f31dd20e5c03e81331bf600dc2a7940902ca36842e383b301fe03242018fdd08823f9c4208b80819324442b740318016124c2908389000e002c36086ef006237ec8c784531b421b9c0fd80cf020a058c0cd80c90f1e0f5c08c40cf80163ba41a78dfb056a051494580cf09f2071a018c6ef0712002c054834f08a62dbc2308f351e820cdc018408384320cdc35f8623088a09548648601103a209c850875504ba429c94183132a460f9c1f583ef06d609b41358705010504ce0058132825b002c03b8a87155a299c0598a788177186400580bb0a4504a608e800b0db62a6208ec63901bd043612491b107c503e613c812c81830f642c6890a817f1a8c1ec40a19536141c6834097801601f203bc00b004601f201bc00b1a65008e0ca82f90016008c54d8096804700dc31c80770506002c0119289173e0ac444486ef1e65025e01b86390506025c3c987970fd21c3c35b80a10c76) (ReplayFast.packedGroup 6 0x4c57e801701d205c417c8fa0802704a41268f1b1a2e005c0b8916324c1002601a81950076019c0d18013158204043af800903ce44d4061846d23fd019e053819506a609e405d8ddf15fa09346fe403b832a09140cd402f832a050c12281848027029c14182f9002600bc0749333015a377a017c03b1e51004e05383bb0026438c9888f32802703a4999897a801b2cbc009802f0172019c006816702ca01e437780ed00fa098426c808900ee412a03cc0b9002600bc27c800d00f201f40b386ef01022a6c7e2835f1ff5020626c901c80f3081c86b400d805e004c29084f900ce003436186e700f2004c377807d005e02e4006852502d6524c112825f091a23a203cc27d00450036009802f09f201e40e3852101e201f405c86ef0102486c9b8800c8103136412f407980fa02e40098521005e019c0f888750dde524c47c84490e3a0682033c15d005f004c29080b90dde01f403c9311002637ec03e86ef0dce148403380b90d8613644c481fb262624f401793f701520814010824903c9019e00980b90dde01f40408067028a435c103948309b22622040c07d00261bbc29080b901b201e626c812e80cf004c37780b909b2255a009c01300fa02e40ca84d91eb5004e00980b909fe1404877847d07f64fdc03e829f09b23c0476981871c65004e05c822d00ce1bc48398673006a01e4040801302c610840f89020810301f40b3827729261c4a03cc067045a3c5c2fa809f00fa02e407782390236084413b406d868a07ca033c09101ba058c0ae815b00be059c03381a7035a06ac15e80e880cf03740b2809102ba056c06b826102ce37ec0b1809f00fa02e403380e921ae4a2c0e3806d24c646441e38139040601de28885130101019e06e8165012205740ad80d704c2059c02f816329e6027c03e80b9045a1b0c07181f10446052403386e900ee070c16b40678baa019c60a807920ea0aba111c1f129e6089c1cb83c681af08b49d180d7042206ae2fa8bf9035508460f6889a81bb024403e80b904ee481426c80dc8123027c03e80b9045a1b0c11c94a1266a4bc48a0807100d2500c13b82310122118c13588cf03e2084204fc0b9045a1b0c27a8475054a3a94077822300da01a48d587dd053602a404f8bdc844708b427a80b9054a11d4752807d0d8615ac148815d125a088a148c3f5120a09da05cc4e108ea148411684f50d3e526414881ed25120a4c14a82a107f602e404e853285432124270429589c245ac18f84e108ea02e4011429391b61382148c4e10a4211d42fa84fc80f301ec54180ff00f22722144c0230c7d0a1eabe81768503402480b94891f2907ae9028276835f092c46c83631d71055e0ae835a80a30fe41fa85f502fe05e431f937102ae13ec028806903d6408488587dd05b206ba13dc217015109d649b8e60814b044448180a484df12b4270426d81ca503c1368281014909b630b8a1d281e0cac0aa80a48387070c1a2826d165e346c289819526c2213c38792de84db54cc344826d0c5a1ae2136d005038500467e78010806f00dc008426b8a320042134cb01002100260048010813f027c00842678fea0042007c00f0021098e3e8801084c32b74008425d896a004207bc0f70021096e4c2801084af1014008425592de0042129cbeb0021091e123801084a33f4c008424995b2004203fc07f002108fe1c58010846f09bc00841ed83da004211ac64b002108c63248010845f191c008422d8c6a0042115c633002108a63098010844f183c008420988ae00420ffc45f002107e632a801083bf182c9969253109a18b48d789c71742284201bc60f006d020e04180f0837f0d140ef414182ba07fa088c617037e0822087c0c3021a043c03d405780c64f3a006c00d00ae05ec0a0817e801b00340fc805681b743dc4698110804b17d40108025182a15d406d42178bd617d435384cd098e13741bc88d10ccd0846011886e83d323641b08e0083a7116404d80e681f70e0407d41218d8a151409041a183ba015a092c553023b16fc7af40fb89a6553c23780fb092d0466801817e806b2cbc03e8119023a135c01a411d8dce1ba482641198d3e138205dd26b244e0cc201ac03501332cbc03e40358d421a7434f81d30d3e026407f83410d3e026435081a105ea1a7408e866523921e4c3b88f19006a046409280ba81331a7c0f486a101320d148e482510f2107a6350869d0d3e074e0e981a1216227620e9c34903d206542968217023a062417a81d3042237ec936928b09b23e4a10bc349068a1b9c374902084231ba47874015802a00fa104ca1d0149080e76a927320dd0806498805e83ff0d24ab741f9854628c20fbc2c903eb05b42244139866e0d140b0400b801604e20f9c00b0fb507c6005872883c7002c45e41df8016232a0eec00b03e503b600580ec83b7002c56b41d580162ff20e8c00b1465071600590388387002ca8c41bb801646820dcc00b0df906de00589ac8367002c47941a380162c120d0c00b15f5066e0058a2c8317002c4e94189801628820c2c00b168106060058bc082e3002c546416180162d2a0afc00b14dd05460058916828f002c489414380162d5a09fc00b13c504ce0058aec8263002c5d2412d80162f62094c00b142d04760058bf08233002c5f9410d80162eea084c00b179504060058a5a81ff002c54b40e18016)) (q (ReplayFast.packedGroup 6 0xb4033803a805b00ac016829c807700c41258193031e1c643df845100760c7c0ba881510560b34246900c807721c41668892807300c402580030a5a00e40a1815f028e054434482f900761b846fc80f510b206440c987e90ed2422c1e781fd0e321efc022803708a20824011803f2035011605a804a8077000c0f840398096000c01c80e10d1200ec0a986e125a2215c850818b085a06fa01dc04b000600ec01cc485009500ce0358857226a1fec01b40078066000c003804b03860c1403588570336010c09f8d270d120994a8d40338006062c003c04b0006001c004c21d02e1001e10d804a800701d40258003033608740844003800e01d400184710011000e003807500ca012c0a9821d000500260258009054e0612004c3ed0ef5001e03a800900ee082400386c704e60d24022806b10b2215c3e487e9226a11c401c8033029a055427b807f07ca015c0318047022201f2019c671069209cc1148007086601242f693910be20ddc23f8079020600ca01cc00700ea002403b804508e201ac42b913510b21fa43e482290412287405783490a8a09cc363819f007a096403f814d01164e4c02a805f007101fe0258689045213dc44283e5030203ec211407d829a08a403a8263029205a411582b904820bbc23684f707da078c91780be8073042c1a485450452082450e800703a6009c02e80e7047e108c2bf82ad0072067c1ba88c7007a05bc2aa4045869209cc104804b00d6011442b814d226a49d41f283ed04c6010c099812902d2503c136824d252a0af4a6b848d1cb901e6068937303f101de286803680cb012c09481d100ca0612004c075000e01dc139834900d6215c89a92c500f2053494d808300f600243cc407b8466152c3a64079a58a03e40a6804480ef012c23887070ba6061203ad059009501ae97c804a808f001c031804680d314b4009406796ba06da02fc499014901669b881f4806b1b8c96680fc8013002401a405580120762028c009052d013e004824e809700240ed404580125572021c00906b900fe004835a807b00242954013801206e2006c1a902ce1d32004cb2f00120264009800d007a0bd4579883f214e361c126819a807b02645978af324b241c2009cb2f00fa144c0098b2f15361c4440b403b82be2aac0704037807600dc086803d001204c406482f50d1e09346c3804b0f2500f601d8037165e043201dc037068a00ec3058b8514162b049f4875e80772cbc00681bb068a1b3c42587e900fa2bcc0094037a0b2032410e80ce803f489c9b881f1003e05ec01ad409053e023410f40298392083411381f8803f007c01481c2803f007c59780e915fa0d141a0818b049a3e840ee8faa803f07c400f9307060a070c01a878102f100d6597853103ba0aea00fc02903e205640aa801f281e009c597800d006a08b4378852308ee489c9ae83050386237404791ab0ff201a404e822900860dfc0a480a9064e011200fc1f106a6070c182832502aa056459781c5045a4d740ee803702fe4dc4109801e806f1e04aa281eb1cd100be8d588dc80530b0400940258a86002a00ec51b0015005e130800e802b03fc1d280de801f002c000851b003a009403d800b0a36060400b800b0a36003c00a40258016000428d8689003a1b8442c87e90fa6216c3dc8759235e2cbc41c846f09a610645a68b69036a00f484582fb05fa0f0c2cd8025019e04cc0b88267000e04b40589225030a02fc1138247031a06c4091860d066e086424040258fd206d43e98b6907862d34269846f10721f24316820f0052099c08781b3004900a601480c1004b028c0918717092e1f8c1c385ae803b41640004017816202cc0b040158d1203fc17c88310311003e199805b03e1002e362800f00be06640cb94f3003a0084005802f002e00fc05e84750d4e02dc8bb90ef03e2041c00a80a90bca059c01280f701b615f40de80d309ba0f1a00bc017005f003c1348165280d005e007855100be00849fb800b165e007414f94f3002e01fc1cb835b1302058c0504017801e017c01093f700162cbc00e829f03e224540b3835b1301002e007805f003a0a7c0108197048605740a0855d009e01649fb874d040215442a9800b0386025c731924b089a0b0c03a85170301002e007805f032e00740a0855d02ba140427f866b0aa617ac2f2867100b60ccc0cc809d0042090c9fb804f002e07340d281e11dea00dc12d82370b360004344800b0a3a24440ef860b24a618c45bf401784fe0ba4186947f2801005600a917700be11d413d803e801f005c8bb801529e6090c02f8b2f27be00fc3538475017a02a410b90f9001e1554017910703e2008c028835b121d00be0358288801f00fc2a6800e802f2cbc02f801d002e02bc04381570e2500665978358802f528400b805f004254f42aa8b2f06b6017c00e815d0aba006200bd4a100be008408d811f2a7a04ec03894f3002e015493383910141005e8ad81a5029e07c4011902080272cbc004c00d002601f40ca8017001204240d181c71536066c053802f04de2732017c0a712b20eec0eb400980fa3aac004401780fa210c004401380fa002400688430026038424d819a80270654009818b0e7a05c2009c19505f20252004c00d001201f40ca9255109e1c3c54d81c0801301f41168195005e00d4004813306a6500c2918129049a) (q (ReplayFast.packedGroup 6 0x4c00380010162000c00e800b001e0fd4684826926e2152c2a1800903ee23a41648333001a0012004c0b1007d000603a80130002001c00e804b01fe05c497c841910b2070c3e98267002a2da2001c01300060094003c0070095000e03a8001000600240254003802600440cb81050602052c08982710532151403880030062004c007826904a20824088816d0afe42b2008c0310026065c0088017020a006c058800f000a006200dc0130006005a00cc031002602c400e800f04d200644ee805907b5005e0098001009e005c00e8007a5f2004c42b870b24aa001a00bc0010386013c20c905901fd004600084cf0022013c0e186890d6a20d43859255252a0402008c013004a000a006c01302424dc400586c509f205a41208225091a097a002c01304d24dc400e801913ba01b4269825e80030d0400280310026003c008860b068e21343ac800d03da18742d080008023004c025801d005900360098209007608549c88c3104a900160098007050600141a3884521020032002c50f00090036025914f00a1001600f800d00220b3400280130a8e413a002c0130062001401d802104ae005c00d8036804300c40348011000a0a0c006813b061a082ca26801f059a0b4401d82c126e201847e39051208e3e5c7bf83cd018a07bc3a887c3089e02ac063904e8023003414190f90042004c00881ff0412154c31f402180260044002802100460c7c2a38013240a0492011c01f000a00440108279019a007c141879d28220b94353803d209d0086009803f1f8e3ff41b28f450a92413a008c021002200cc7fe4021807600140088255003e008401182790662059c21340238506008a010d3cf00810046009800d003e00ec002803f0022016c16d8253050a152c0f480348023004c01d8005001a00e401f801f05b6094c12d8333063e0084429812b023a150c01480370452287400890f7006a0074943847b08fa009c0ce802f0056419480486af20bd00ae01d801f04a60b040ea823b00560be414040358026001c017c6cf108a420401a804a805300c400983fd001e006a010c013066600ec002800d005e007c16f854b02e6002c12b8007006e1824010861d0026001c2d0804a8043004c01d800504ae00dc2a581990516003414181f90052089c01081cb27ee01cc9e289108073004c01c8199015900e601c937102fd00e601f831f096100be0028053005e00fc1478053000a09d418f817726e2010c0c183651de100be009803b0a9605cc12b877d006d001600980050aa6004c0188005005e05cc199818f0496005c003914b0d9d00be0068005005e00e409a800c808724746dd4041807e407a00dc013000e1824970804a800b006c01d800d005e00147988f610d5e3d62002c01b001a00ec88a8005005e01047058e370d5e38c2020c03b03063bc478286af1dfd001601880130036010c006802f0506010411a822f008e01bc09b80450d8a003c1fa8023000a014a022c00d005e006c0218041046a08bc0238137003e011401e404780260034077803b023600740758d391aee1abc6c14043802623e42aa4041801a057400f803b007a1304353825d097e067c0178043040a0104110942280870034017831f008605a4068805280870c7c006801f02ba00f408a828302310106006815d003e00f43538279005e0a0c194809302d61e7200dc00d003e0a0c09e801b022e041c02080cb26e2230a020c013001a006c25d803b003e1a9c12e84b7003a0a0c08e814d0a9a001c511805100021fcc01a401b801a54f4079801b004204f497894a1005e0a0c0be82872972026c856828f26fa00f42df402f85060ffa006c013001a01ec009800d005e23a42a5904e805f004c006803f02ba010c2a5802f0081010e009803f02ba001c18f9156801b0a0c006933301590036021800d05064dc498880af015a05dc00d82be8087489c006c00d0506010c01181f11d71010e119804102ba00be02a8012801b004c017854b00f600340b1803981aa014a017c013005e152c017800d0e9a058c142402f846623a46be81af063e00fa00fc283008600e401780e500ae011c02483fd03860c1400f9359013a013415988dc803f070c182808f11ba3ff400f840d1b490126009854b0091011e00980490a96004c01b802f0072010ca07805d04c60a0c023826d0392070c1828fe9047a007c0b482ca80af010c023828303860c147fc404da6e20b2a017c03900860124023828303860c1401d8ffd1ff201340098ffd006e00bc0ba8e65091a150c7fd402f8452095c09392271a2e059c017404d87fa10346d3935902da05cc165403980860a0c0e1830503e200e2024c0430506070c1828ffe808f004c1048047009a02140244055868a001a026c5530025012600985470026002c0238209006e07fc14181c3060a001c47c92191cd2023c4088517084d011e02180130aa60a0c0e18305008e0aac43e40478a8e004a022c4df002500ee2cd804b0ed220cc840806a8073008c7f44033851a39ea003c003000e00e401980e08073012c3448007006e086c92d819a805b0be410d84190311001e0258003000e0026004818a800f012c34486e110be429c42c87e90ee2216c404800700720d04025868921161da41e7859b05f2082411483fd04f214b46fc804d01ea092c0fe81f904aa095c9b8822b039e) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33988 : (runProg 6 (evenMask 217) (s33988,get4 s33988 0) p33988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h47 h60 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s33988 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R Z7703 u31 31),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z5251 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,Z5823,Z1928,Z1928⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z6978 u110 110),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4230 u87 87),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1280 121),Z5362,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2137 42),Z6118,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2979 121),(R Z7160 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4388,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1423,Z5483,Z1423,Z1423⟩,⟨(R Z2345 u110 110),Z6450,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7389 u47 47),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4650,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,(R Z5659 u103 103),Z1712,Z1712⟩,⟨Z2611,(R Z6694 u110 110),Z2611,Z2611⟩,⟨Z3589,(R Z7554 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R (R Z7738 u31 31) u47 47),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5283 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5852,Z1966,Z1966⟩,⟨(R u53 Z2808 53),Z7010,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4268,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1317,Z5393,Z1317,Z1317⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z7228,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z546,Z4420,Z546,Z546⟩,⟨Z1481,Z5505,Z1481,Z1481⟩,⟨Z2439,Z6493,Z2439,Z2439⟩,⟨Z3372,(R Z7430 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),Z4692,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,Z5687,Z1776,Z1776⟩,⟨Z2670,(R Z6826 u47 47),Z2670,Z2670⟩,⟨Z3637,(R Z7634 u31 31),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R (R Z7778 u31 31) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1151 u31 31),(R Z5303 u87 87),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2033,Z5982,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z7056,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4297,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2233,Z6298,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7261 u31 31) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4509,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z5540 u103 103),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨Z2485,Z6538,Z2485,Z2485⟩,⟨Z3489,(R Z7455 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z905,(R Z5193 u87 87),Z905,Z905⟩,⟨(R u4 Z1827 4),(R Z5723 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z6904,Z2715,Z2715⟩,⟨Z3692,(R Z7653 u31 31),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3930 u103 103),(R Z7824 u47 47),(R u68 Z164 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5329 u103 103),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2077 u103 103),Z6053,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2928 57),(R Z7114 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4344,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1387,Z5452,Z1387,Z1387⟩,⟨(R (R Z2289 u106 106) u124 124),Z6370,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7304 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4594,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1618 32),Z5570,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6622,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3539,(R Z7484 u110 110),Z3539,Z3539⟩⟩,⟨⟨Z958,(R Z5218 u87 87),Z958,Z958⟩,⟨(R u68 Z1863 68),Z5792,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3741,(R Z7679 u47 47),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z7714 u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z5256 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z5828,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6985,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4240 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1291,(R Z5367 u103 103),Z1291,Z1291⟩,⟨(R u42 Z2143 42),Z6138,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7182,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z493,Z4398,Z493,Z493⟩,⟨(R Z1444 u124 124),Z5488,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2350,Z6456,Z2350,Z2350⟩,⟨Z3325,Z7404,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4658,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1735,Z5673,Z1735,Z1735⟩,⟨Z2635,(R Z6745 u47 47),Z2635,Z2635⟩,⟨Z3595,Z7568,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R Z7745 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1088 22),(R Z5287 u87 87),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1974 u110 110),Z5858,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7019 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4277,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1328,Z5399,Z1328,Z1328⟩,⟨Z2213,Z6234,Z2213,Z2213⟩,⟨(R u60 Z3060 60),(R Z7235 u47 47),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u4 Z555 4),Z4484,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,Z5524,Z1495,Z1495⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6498 u31 31),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3380,(R Z7435 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z845 65),Z4701,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨(R u60 Z2677 60),(R Z6836 u47 47),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3649,(R Z7639 u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R (R Z7784 u31 31) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1155 u31 31),(R Z5312 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2046,Z5998,Z2046,Z2046⟩,⟨(R u128 Z2899 128),Z7075,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4308,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨Z2239,(R Z6314 u31 31),Z2239,Z2239⟩,⟨Z3158,Z7272,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),(R Z4524 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),Z5555,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2489,(R Z6558 u47 47),Z2489,Z2489⟩,⟨Z3498,Z7462,Z3498,Z3498⟩⟩,⟨⟨(R Z915 u86 86),(R Z5199 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1834 4),(R Z5728 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6911,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3710,(R (R Z7657 u31 31) u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4190 u87 87),(R Z7834 u47 47),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z5334,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u103 103),Z6070,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2932 121),Z7123,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4351,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5458 u103 103),Z1391,Z1391⟩,⟨(R Z2293 u124 124),Z6394,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3244 128),Z7338,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4608,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5575,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2576,(R Z6642 u47 47),Z2576,Z2576⟩,⟨Z3559,(R Z7503 u31 31),Z3559,Z3559⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5224 u87 87) u103 103),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1879 53),Z5800,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6955 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3756,(R Z7688 u31 31),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7723 u110 110),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z5262 u87 87) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z5834,Z1942,Z1942⟩,⟨(R u117 Z2781 117),Z6993,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4250 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z5382,Z1305,Z1305⟩,⟨(R u42 Z2154 42),(R Z6154 u110 110),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3010 57),(R Z7193 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,Z4408,Z517,Z517⟩,⟨Z1452,Z5494,Z1452,Z1452⟩,⟨(R u42 Z2359 42),Z6466,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3339,Z7417,Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4672,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1760 u106 106),Z5678,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R Z6797 u31 31),Z2660,Z2660⟩,⟨Z3615,Z7581,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R Z7756 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1098 22),(R Z5292 u87 87),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1984,Z5865,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R Z7027 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4283,Z334,Z334⟩,⟨Z1332,Z5404,Z1332,Z1332⟩,⟨Z2219,Z6250,Z2219,Z2219⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z7245 u47 47),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4488,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,Z5528,Z1499,Z1499⟩,⟨Z2467,Z6514,Z2467,Z2467⟩,⟨Z3417,(R Z7440 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z864,Z4705,Z864,Z864⟩,⟨Z1805,Z5698,Z1805,Z1805⟩,⟨Z2693,(R Z6871 u47 47),Z2693,Z2693⟩,⟨Z3675,Z7644,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3879,(R (R Z7792 u31 31) u110 110),(R u4 Z155 4)⟩,⟨(R u32 Z1191 32),Z5318,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2056,(R Z6018 u47 47),Z2056,Z2056⟩,⟨Z2904,Z7083,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z372 68),Z4316,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,Z5429,Z1375,Z1375⟩,⟨(R u42 Z2243 42),Z6330,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3182 u64 64),(R Z7280 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4536 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5560,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u128 Z2499 128),(R Z6581 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3506,(R Z7470 u110 110),Z3506,Z3506⟩⟩,⟨⟨Z930,(R Z5204 u87 87),Z930,Z930⟩,⟨(R u68 Z1848 68),(R Z5736 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6923 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3716,(R Z7663 u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4198 u87 87),(R Z7844 u110 110),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),Z5339,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6082,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2937 121),Z7132,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),Z5473,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2318 u47 47),Z6410,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3263,(R Z7349 u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z690 78),Z4629,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),Z5580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u58 58),(R Z6662 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3566,Z7512,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z976 4),(R Z5229 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z5809,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z6965,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3761,(R Z7693 u110 110),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7730 u47 47),(R u65 Z27 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z5267 u87 87) u103 103),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨(R u117 Z2787 117),(R Z7003 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4256,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1312 u58 58),Z5389,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6194,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u57 Z3014 57),(R Z7199 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4416,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1472,Z5499,Z1472,Z1472⟩,⟨(R Z2372 u14 14),(R Z6478 u110 110),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3353,Z7424,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z799 78),Z4680,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1764 u106 106),Z5682,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z6821,Z2665,Z2665⟩,⟨Z3619,Z7618,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7764 u110 110),Z88⟩,⟨(R u22 Z1102 22),(R Z5298 u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2002 u47 47),Z5958,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2859,(R Z7034 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),Z4288,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,Z5411,Z1337,Z1337⟩,⟨Z2223,Z6274,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7253 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4496,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1504 32),(R Z5535 u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6520 u110 110),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3430,Z7448,Z3430,Z3430⟩⟩,⟨⟨Z888,Z4716,Z888,Z888⟩,⟨(R Z1817 u103 103),Z5704,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2704,Z6895,Z2704,Z2704⟩,⟨Z3684,(R Z7648 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R Z7809 u47 47),(R u68 Z160 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5323,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2071,Z6042,Z2071,Z2071⟩,⟨(R u57 Z2921 57),Z7107,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4336,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1379,Z5447,Z1379,Z1379⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6350,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R Z3209 u110 110),Z7293,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4547 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5565,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6606,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R Z7479 u110 110),Z3531,Z3531⟩⟩,⟨⟨Z942,(R Z5213 u87 87),Z942,Z942⟩,⟨(R u68 Z1857 68),(R Z5745 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6930,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3735,Z7673,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4212 u87 87) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),Z5356,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6102,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R Z7140 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z436,Z4366,Z436,Z436⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5477,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2334,Z6426,Z2334,Z2334⟩,⟨(R u128 Z3304 128),(R Z7365 u31 31),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4642,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5654 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R Z6678 u47 47),Z2607,Z2607⟩,⟨Z3572,(R Z7527 u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z986 4),(R Z5234 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5818,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z6971,Z2753,Z2753⟩,⟨Z3775,(R Z7699 u31 31),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7707,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z5252 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z5824,Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R Z6979 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4233 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,(R Z5364 u103 103),Z1288,Z1288⟩,⟨(R u42 Z2138 42),Z6122,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2981 121),(R (R Z7167 u47 47) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4392,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1441 u96 96),Z5484,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2346 u110 110),Z6453,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z7392 u47 47) u110 110),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4652,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u42 Z1720 42),(R Z5661 u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2613,(R Z6696 u110 110),Z2613,Z2613⟩,⟨Z3591,(R Z7558 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7739 u31 31),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z5284 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),Z5853,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2809 53),(R Z7012 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4270 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1325,Z5395,Z1325,Z1325⟩,⟨Z2204,(R Z6218 u110 110),Z2204,Z2204⟩,⟨(R u121 Z3039 121),(R Z7229 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4472 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,Z5508,Z1485,Z1485⟩,⟨(R (R Z2449 u79 79) u103 103),Z6494,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3373,(R Z7431 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z825 1),Z4693,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,Z5689,Z1779,Z1779⟩,⟨(R u60 Z2671 60),Z6827,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3641,Z7635,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R (R Z7779 u31 31) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1152,(R Z5305 u87 87),Z1152,Z1152⟩,⟨Z2034,Z5986,Z2034,Z2034⟩,⟨(R Z2885 u64 64),Z7062,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4298,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z5420 u103 103),Z1349,Z1349⟩,⟨Z2236,Z6302,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7262 u31 31) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4511,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1513 32),(R Z5541 u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u128 Z2486 128),Z6542,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3491,(R Z7456 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R Z911 u86 86),(R Z5194 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1828 4),(R Z5725 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),Z6906,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3696,(R Z7654 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3954,(R (R Z7827 u47 47) u110 110),(R u68 Z165 68)⟩,⟨Z1235,Z5331,Z1235,Z1235⟩,⟨(R Z2078 u103 103),Z6054,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7115 u47 47),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z4346,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,⟨(R Z2290 u106 106),Z6378,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7332,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4596,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1620 32),Z5571,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6630,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R Z7486 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R Z964 u87 87),(R Z5220 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1864 68),Z5794,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6941,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3743,(R (R Z7682 u47 47) u110 110),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7715 u47 47),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z5257 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1938,Z5830,Z1938,Z1938⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6988 u110 110),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4246 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,(R Z5369 u103 103),Z1299,Z1299⟩,⟨(R u42 Z2147 42),Z6142,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7184 u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u15 Z500 15),Z4401,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5490,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2351,(R Z6457 u31 31),Z2351,Z2351⟩,⟨Z3331,(R Z7407 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4660,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1739,Z5674,Z1739,Z1739⟩,⟨Z2639,Z6779,Z2639,Z2639⟩,⟨Z3596,(R Z7575 u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R Z7751 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1090 22),(R Z5288 u87 87),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z1975 u110 110),Z5859,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2819 53),Z7022,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4279,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1329,Z5401,Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z6238,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 Z3061 60),(R Z7239 u31 31),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u4 Z557 4),Z4485,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,Z5525,Z1496,Z1496⟩,⟨(R (R Z2453 u79 79) u103 103),Z6502,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3412,Z7437,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5694,Z1789,Z1789⟩,⟨(R u60 Z2683 60),(R Z6839 u31 31),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3651,(R Z7640 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R (R Z7787 u31 31) u110 110),(R u4 Z152 4)⟩,⟨Z1182,Z5313,Z1182,Z1182⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨(R u128 Z2900 128),Z7076,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4310,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1372,Z5425,Z1372,Z1372⟩,⟨Z2240,Z6318,Z2240,Z2240⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z7274 u110 110),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z595,(R Z4526 u103 103),Z595,Z595⟩,⟨Z1533,Z5557,Z1533,Z1533⟩,⟨(R u128 Z2490 128),Z6562,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3500,(R Z7464 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R Z916 u86 86),(R Z5200 u87 87),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),(R Z5730 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z6913 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3712,(R Z7658 u31 31),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4192 u87 87),(R (R Z7837 u47 47) u110 110),(R u68 Z169 68)⟩,⟨(R u57 Z1253 57),Z5335,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2082,Z6074,Z2082,Z2082⟩,⟨(R u121 Z2933 121),(R Z7124 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4353,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5460 u103 103),Z1392,Z1392⟩,⟨(R (R Z2294 u106 106) u124 124),Z6402,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 Z3245 128),(R Z7339 u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z684 78),Z4616,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5576,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2581 u58 58),Z6646,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3560,Z7504,Z3560,Z3560⟩⟩,⟨⟨(R Z969 u87 87),(R Z5226 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1883 53),Z5801,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2744 117),Z6960,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3758,Z7689,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R Z7724 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z5263 u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1944,Z5837,Z1944,Z1944⟩,⟨(R u117 Z2782 117),Z6995,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4251 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1309,Z5383,Z1309,Z1309⟩,⟨(R (R u42 Z2157 42) u58 58),Z6162,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z3011 57),Z7195,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z522,Z4413,Z522,Z522⟩,⟨(R Z1469 u31 31),Z5495,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u42 Z2360 42),Z6470,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3341,Z7418,Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4673,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1761,Z5679,Z1761,Z1761⟩,⟨Z2661,(R Z6803 u47 47),Z2661,Z2661⟩,⟨Z3616,Z7583,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3858,(R Z7759 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1099 22),(R Z5294 u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1996,Z5868,Z1996,Z1996⟩,⟨(R u117 Z2833 117),(R Z7028 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4284,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,Z5407,Z1334,Z1334⟩,⟨Z2220,(R Z6258 u31 31),Z2220,Z2220⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7248 u31 31),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4489,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨Z2469,Z6515,Z2469,Z2469⟩,⟨Z3422,(R Z7441 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u22 Z871 22),Z4706,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R Z1813 u103 103),Z5700,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2696,(R (R Z6878 u47 47) u110 110),Z2696,Z2696⟩,⟨Z3677,Z7645,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R (R Z7794 u31 31) u47 47),(R u4 Z157 4)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5319,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2067,Z6022,Z2067,Z2067⟩,⟨(R u128 Z2905 128),(R Z7086 u31 31),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4324,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1376,Z5430,Z1376,Z1376⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6334 u110 110),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R Z3183 u58 58),(R Z7284 u47 47),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4538 u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1592,Z5561,Z1592,Z1592⟩,⟨(R u128 Z2500 128),(R (R Z6586 u31 31) u110 110),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3527,(R Z7471 u47 47),Z3527,Z3527⟩⟩,⟨⟨Z935,(R Z5206 u87 87),Z935,Z935⟩,⟨(R u68 Z1851 68),(R Z5739 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6926,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3719,(R Z7664 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4199 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R Z5352 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z6086 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7133 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4361,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u60 Z1398 60),Z5474,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2319 u47 47),(R Z6414 u31 31),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u128 Z3292 128),(R Z7350 u47 47),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4632,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,Z6666,Z2600,Z2600⟩,⟨Z3568,(R Z7513 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z978 4),(R Z5230 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5812,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6966,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3762,(R Z7694 u47 47),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R Z7735 u31 31),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),(R Z5277 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1954,Z5842,Z1954,Z1954⟩,⟨(R Z2805 u86 86),(R Z7004 u31 31),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u78 Z269 78),Z4258,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1313 u58 58),Z5390,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6202,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u57 Z3015 57),Z7216,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4417,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1473 u31 31),Z5501,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2428,(R Z6481 u47 47),Z2428,Z2428⟩,⟨Z3355,(R Z7425 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4686,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨Z2666,Z6823,Z2666,Z2666⟩,⟨Z3620,(R Z7620 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,(R Z7771 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R Z5299 u87 87),Z1135,Z1135⟩,⟨(R Z2003 u47 47),Z5962,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2878,Z7041,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,Z5413,Z1338,Z1338⟩,⟨Z2224,(R Z6278 u110 110),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7254 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4500,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u22 Z1505 22),(R Z5536 u103 103),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6526,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3460,(R Z7449 u110 110),Z3460,Z3460⟩⟩,⟨⟨Z892,Z4720,Z892,Z892⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨Z2705,(R Z6897 u110 110),Z2705,Z2705⟩,⟨Z3686,(R Z7649 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R (R Z7812 u47 47) u110 110),(R u68 Z161 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z5325,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2072,Z6046,Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z7108,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,Z4337,Z387,Z387⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6354,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3211,Z7295,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z634 78),(R Z4548 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5566,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6610,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R Z7480 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z943,(R Z5214 u87 87),Z943,Z943⟩,⟨(R u68 Z1859 68),(R Z5748 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6934,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3737,(R Z7674 u110 110),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4224 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),Z5357,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6106,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),(R (R Z7141 u31 31) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,Z4368,Z440,Z440⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5479,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R (R Z7367 u31 31) u47 47),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4643,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5656 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6682,Z2608,Z2608⟩,⟨Z3574,(R Z7528 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5247 u87 87) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z5819,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z6972,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z7700 u31 31),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R Z7708 u110 110),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z5253 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,Z5826,Z1933,Z1933⟩,⟨(R u53 Z2759 53),Z6982,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4234 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1289,(R Z5365 u103 103),Z1289,Z1289⟩,⟨(R u42 Z2140 42),Z6126,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7176,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4394,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5486,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2347,Z6454,Z2347,Z2347⟩,⟨Z3317,(R Z7393 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z710 15),Z4653,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u42 Z1726 42),(R Z5662 u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2623,(R Z6702 u47 47),Z2623,Z2623⟩,⟨Z3593,(R (R Z7561 u47 47) u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3831,Z7743,(R u65 Z33 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5285 u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z1972 u110 110),Z5855,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2810 53),(R Z7013 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4271 u103 103),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1326,Z5396,Z1326,Z1326⟩,⟨(R Z2210 u47 47),(R Z6222 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3040 121),Z7233,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4478,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,(R Z5521 u103 103),Z1487,Z1487⟩,⟨(R Z2450 u79 79),Z6495,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3375,Z7432,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5691,Z1782,Z1782⟩,⟨(R u60 Z2674 60),Z6829,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3642,Z7637,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R Z7782 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5308 u87 87),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2038,Z5990,Z2038,Z2038⟩,⟨(R u128 Z2893 128),Z7070,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4300,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1363 u31 31),Z5422,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2237,Z6306,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7266,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4512,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5552,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨Z2487,Z6550,Z2487,Z2487⟩,⟨Z3493,(R (R Z7457 u31 31) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z913 u86 86),(R Z5196 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5726 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),(R Z6908 u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3707,(R Z7655 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3958,(R Z7828 u110 110),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),Z5332,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u103 103),Z6058,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2930 121),(R Z7119 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4348,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R Z5456 u103 103),Z1389,Z1389⟩,⟨(R (R Z2291 u106 106) u124 124),Z6382,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3237 u31 31) u47 47),Z7333,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u78 Z680 78),Z4600,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1623 32),Z5572,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6634,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,Z7501,Z3543,Z3543⟩⟩,⟨⟨(R Z966 u87 87),(R Z5221 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R Z6942 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3746,(R Z7683 u110 110),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7719 u110 110),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z5260 u87 87) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z5831,Z1939,Z1939⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z6989 u47 47),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4248 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R Z5371 u103 103),Z1300,Z1300⟩,⟨(R u42 Z2149 42),Z6146,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7185 u47 47),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u15 Z506 15),Z4403,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5492,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u42 Z2353 42),(R Z6458 u31 31),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3335,Z7412,Z3335,Z3335⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4666,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1744,Z5675,Z1744,Z1744⟩,⟨Z2648,Z6787,Z2648,Z2648⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,Z7754,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1093 22),(R Z5290 u87 87),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1976 u110 110),Z5862,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2820 53),(R Z7023 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4280,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1330,Z5402,Z1330,Z1330⟩,⟨Z2216,Z6245,Z2216,Z2216⟩,⟨(R u60 Z3062 60),Z7241,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z560 4),Z4486,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,Z5526,Z1497,Z1497⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3413,Z7438,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),Z4703,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R u60 Z2684 60),(R Z6845 u47 47),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3671,Z7641,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R (R Z7788 u31 31) u47 47),(R u4 Z153 4)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z5315,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2053,Z6010,Z2053,Z2053⟩,⟨(R u128 Z2902 128),(R Z7078 u110 110),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4312,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1373,Z5426,Z1373,Z1373⟩,⟨Z2241,Z6322,Z2241,Z2241⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7275 u47 47),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4528 u103 103),Z599,Z599⟩,⟨(R u78 Z1536 78),Z5558,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 Z2497 128),(R Z6570 u31 31),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3501,(R Z7465 u47 47),Z3501,Z3501⟩⟩,⟨⟨Z917,(R Z5201 u87 87),Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5731 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),(R Z6914 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3713,Z7661,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4194 u87 87),(R Z7840 u47 47),(R u68 Z170 68)⟩,⟨(R u57 Z1254 57),Z5336,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z6077,Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z7128 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5462 u103 103),Z1393,Z1393⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨(R u128 Z3246 128),(R Z7340 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z686 78),Z4620,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5577,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2582 u58 58),Z6654,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3563,(R Z7508 u110 110),Z3563,Z3563⟩⟩,⟨⟨Z970,(R Z5227 u87 87),Z970,Z970⟩,⟨(R u53 Z1885 53),Z5802,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z6962 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3759,Z7691,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R (R Z7727 u47 47) u110 110),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5264 u87 87) u103 103),Z1023,Z1023⟩,⟨Z1945,Z5838,Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z6997 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,(R Z4252 u87 87),Z228,Z228⟩,⟨(R Z1310 u58 58),Z5386,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6170,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u57 Z3012 57),Z7196,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z529,Z4414,Z529,Z529⟩,⟨(R Z1470 u31 31),Z5497,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2362,Z6474,Z2362,Z2362⟩,⟨Z3351,(R Z7420 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4676,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1762 u106 106),Z5680,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,Z6819,Z2662,Z2662⟩,⟨Z3617,(R Z7584 u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3859,(R Z7760 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1100 22),(R Z5296 u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1998 u47 47),Z5895,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2834 117),(R (R Z7031 u47 47) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4285,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,Z5408,Z1335,Z1335⟩,⟨Z2221,Z6262,Z2221,Z2221⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),Z7249,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4491,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1501 32),Z5531,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2472,(R Z6517 u110 110),Z2472,Z2472⟩,⟨Z3424,(R Z7444 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u22 Z875 22),Z4708,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1814 u103 103),Z5701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2698,Z6886,Z2698,Z2698⟩,⟨Z3680,Z7646,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R Z7800 u47 47),(R u4 Z158 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5320,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2068,Z6030,Z2068,Z2068⟩,⟨Z2908,(R Z7091 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z377 68),(R Z4328 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1377,Z5445,Z1377,Z1377⟩,⟨(R u42 Z2246 42),(R Z6338 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u128 Z3197 128),(R (R Z7287 u47 47) u110 110),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4540 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5562,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2502 u110 110),(R Z6594 u31 31),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3528,(R Z7475 u110 110),Z3528,Z3528⟩⟩,⟨⟨Z938,(R Z5207 u87 87),Z938,Z938⟩,⟨(R u68 Z1853 68),(R Z5741 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z6928 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3721,(R Z7670 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4208 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z5354,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z6090 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z7134 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5475,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2320,Z6418,Z2320,Z2320⟩,⟨(R u128 Z3293 128),(R Z7358 u110 110),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u78 Z695 78),Z4636,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),Z5583,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,(R Z6674 u110 110),Z2601,Z2601⟩,⟨Z3569,(R Z7518 u110 110),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z980 4),(R Z5231 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z5816,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R Z6967 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,Z7695,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R Z7736 u31 31),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z5278 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,Z5843,Z1962,Z1962⟩,⟨Z2806,(R (R Z7005 u31 31) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R Z277 u86 86),Z4260,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1314 u58 58),Z5391,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z7221,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4418,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1475,Z5502,Z1475,Z1475⟩,⟨Z2430,(R Z6482 u47 47),Z2430,Z2430⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨Z811,Z4688,Z811,Z811⟩,⟨Z1770,Z5685,Z1770,Z1770⟩,⟨Z2667,Z6824,Z2667,Z2667⟩,⟨Z3633,(R Z7624 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3863,(R (R Z7772 u31 31) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1139,(R Z5301 u87 87),Z1139,Z1139⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z7044 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4293,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,Z5414,Z1339,Z1339⟩,⟨Z2225,Z6286,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7259 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4506,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R Z5537 u103 103),Z1507,Z1507⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6533 u31 31),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3462,(R Z7450 u47 47),Z3462,Z3462⟩⟩,⟨⟨Z894,Z4730,Z894,Z894⟩,⟨(R u4 Z1822 4),(R Z5718 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),(R Z6898 u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3690,Z7650,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R Z7820 u47 47),(R u68 Z162 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z5326,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2073,Z6050,Z2073,Z2073⟩,⟨(R u57 Z2926 57),(R Z7109 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4339,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,Z5449,Z1385,Z1385⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7298 u31 31),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4552 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5567,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6614 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩,⟨⟨Z947,(R Z5215 u87 87),Z947,Z947⟩,⟨(R u68 Z1860 68),(R Z5752 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6935,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3738,(R Z7675 u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4226 u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1277 121),Z5358,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),(R (R Z7142 u31 31) u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4376,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5481,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R Z2342 u110 110),(R Z6434 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7385 u47 47),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4644,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5657 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,(R (R Z6689 u47 47) u110 110),Z2609,Z2609⟩,⟨Z3575,(R Z7534 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z989 4),(R Z5249 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z6973 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R (R Z7701 u31 31) u110 110),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3787,Z7712,(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R Z5254 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z5827,Z1935,Z1935⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z6983 u31 31),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4238 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1290,(R Z5366 u103 103),Z1290,Z1290⟩,⟨(R u42 Z2141 42),Z6130,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2999,(R Z7179 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),Z4396,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5487,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u42 Z2349 42),Z6455,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3319,Z7401,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z716 15),Z4656,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u42 Z1729 42),Z5672,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2634,Z6736,Z2634,Z2634⟩,⟨Z3594,Z7567,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7744 u110 110),(R u65 Z34 65)⟩,⟨(R u22 Z1087 22),(R Z5286 u87 87),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z7016,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4272 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1327,Z5397,Z1327,Z1327⟩,⟨(R Z2212 u47 47),Z6226,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3041 121),(R Z7234 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4480,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1490,Z5523,Z1490,Z1490⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6497 u31 31),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3376,Z7434,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5692,Z1787,Z1787⟩,⟨(R u60 Z2675 60),(R Z6830 u31 31),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3644,Z7638,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R (R Z7783 u31 31) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1154 u31 31),(R Z5309 u87 87),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2044,(R Z5994 u31 31),Z2044,Z2044⟩,⟨(R u128 Z2894 128),(R Z7073 u31 31),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4306,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1364 u31 31),Z5423,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7268 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4520 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u22 Z1518 22),Z5554,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u128 Z2488 128),(R Z6554 u110 110),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3495,(R (R Z7458 u31 31) u47 47),Z3495,Z3495⟩⟩,⟨⟨Z914,(R (R Z5197 u87 87) u103 103),Z914,Z914⟩,⟨(R u4 Z1833 4),(R Z5727 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),Z6910,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3708,(R (R Z7656 u31 31) u110 110),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3966,(R Z7830 u47 47),(R u68 Z167 68)⟩,⟨(R u57 Z1242 57),Z5333,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u103 103),(R Z6066 u31 31),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2931 121),Z7120,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4349,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5457 u103 103),Z1390,Z1390⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6386 u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u128 Z3243 128),(R Z7334 u31 31),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z681 78),Z4604,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5573,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2560,(R Z6638 u110 110),Z2560,Z2560⟩,⟨Z3555,Z7502,Z3555,Z3555⟩⟩,⟨⟨Z967,(R Z5223 u87 87),Z967,Z967⟩,⟨(R u53 Z1874 53),Z5798,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R Z6943 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3747,(R Z7685 u47 47),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7720 u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z5261 u87 87) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1941,Z5833,Z1941,Z1941⟩,⟨(R u117 Z2780 117),(R Z6992 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4249 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R Z5372 u103 103),Z1302,Z1302⟩,⟨(R u42 Z2151 42),Z6150,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7188,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u15 Z512 15),Z4406,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨(R u42 Z2354 42),Z6462,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3337,(R Z7414 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1750,Z5676,Z1750,Z1750⟩,⟨Z2649,(R Z6790 u47 47),Z2649,Z2649⟩,⟨Z3614,(R Z7579 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R Z7755 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1097 22),(R Z5291 u87 87),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1981,Z5864,Z1981,Z1981⟩,⟨(R u53 Z2821 53),(R Z7024 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4281,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1331,Z5403,Z1331,Z1331⟩,⟨Z2217,Z6246,Z2217,Z2217⟩,⟨(R u60 Z3072 60),Z7242,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z561 4),Z4487,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,Z5527,Z1498,Z1498⟩,⟨Z2465,Z6513,Z2465,Z2465⟩,⟨Z3415,Z7439,Z3415,Z3415⟩⟩,⟨⟨Z859,Z4704,Z859,Z859⟩,⟨Z1799,Z5697,Z1799,Z1799⟩,⟨Z2689,(R Z6860 u47 47),Z2689,Z2689⟩,⟨Z3674,(R Z7643 u31 31),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R (R (R Z7791 u31 31) u47 47) u110 110),(R u4 Z154 4)⟩,⟨(R u22 Z1186 22),(R Z5316 u103 103),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2055,(R Z6014 u110 110),Z2055,Z2055⟩,⟨(R u128 Z2903 128),(R Z7079 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4314,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1374,Z5427,Z1374,Z1374⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z7279 u110 110),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4532 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u78 Z1545 78),Z5559,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2498,(R Z6578 u31 31),Z2498,Z2498⟩,⟨Z3505,Z7469,Z3505,Z3505⟩⟩,⟨⟨Z924,(R Z5202 u87 87),Z924,Z924⟩,⟨(R u4 Z1838 4),(R Z5732 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6920,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3715,Z7662,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4196 u87 87),(R (R Z7843 u47 47) u110 110),(R u68 Z171 68)⟩,⟨Z1256,Z5338,Z1256,Z1256⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6078,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2936 121),Z7129,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4355,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5463 u103 103),Z1394,Z1394⟩,⟨(R Z2316 u47 47),Z6407,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 Z3247 128),(R Z7344 u31 31),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4624,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5579,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2584 u58 58),(R Z6658 u110 110),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3564,Z7510,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z973 4),(R Z5228 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1887 53),Z5805,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),Z6963,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3760,Z7692,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R Z7728 u110 110),(R u65 Z26 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z5266 u87 87) u103 103),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1949,Z5839,Z1949,Z1949⟩,⟨(R u117 Z2785 117),(R Z6998 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4254,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1311 u58 58),Z5388,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6174,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z3013 57),(R Z7198 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z535,Z4415,Z535,Z535⟩,⟨(R Z1471 u31 31),Z5498,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u42 Z2365 42),(R Z6477 u110 110),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3352,Z7423,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z797 78),Z4678,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1763 u106 106),Z5681,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,(R Z6820 u31 31),Z2663,Z2663⟩,⟨Z3618,(R (R Z7601 u31 31) u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,(R (R Z7763 u47 47) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1101 22),(R Z5297 u87 87),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2001 u47 47),Z5954,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2843 117),(R Z7032 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4287,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,Z5410,Z1336,Z1336⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),Z7251,(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4493,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5534 u103 103),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6518 u110 110),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3427,Z7447,Z3427,Z3427⟩⟩,⟨⟨(R u22 Z882 22),Z4714,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨Z2699,(R Z6892 u31 31),Z2699,Z2699⟩,⟨Z3682,Z7647,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R Z7805 u47 47),(R u68 Z159 68)⟩,⟨(R u32 Z1202 32),Z5321,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2070,Z6034,Z2070,Z2070⟩,⟨(R u57 Z2920 57),(R Z7103 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4334,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1378,Z5446,Z1378,Z1378⟩,⟨(R u60 Z2248 60),Z6342,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u128 Z3199 128),(R Z7290 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4546 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5564,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,⟨Z3530,(R Z7476 u47 47),Z3530,Z3530⟩⟩,⟨⟨Z941,(R Z5208 u87 87),Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z5742 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z6929 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3733,Z7671,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4210 u87 87) u103 103),Z175,Z175⟩,⟨(R u121 Z1271 121),Z5355,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z7137 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1406 32),Z5476,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2321 u47 47),Z6422,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3298 128),(R Z7364 u31 31),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4641,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1694 65),Z5586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6676 u110 110),Z2602,Z2602⟩,⟨Z3570,(R Z7522 u31 31),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z984 4),(R Z5233 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z5817,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z6968 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3764,(R Z7698 u31 31),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R (R Z7737 u31 31) u110 110),(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),(R Z5281 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z5845,Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R (R Z7006 u31 31) u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨Z1316,Z5392,Z1316,Z1316⟩,⟨Z2193,Z6210,Z2193,Z2193⟩,⟨(R u121 Z3037 121),Z7227,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4419,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨Z2433,Z6486,Z2433,Z2433⟩,⟨Z3359,Z7429,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5686,Z1773,Z1773⟩,⟨(R u60 Z2668 60),(R Z6825 u110 110),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3635,Z7633,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3864,(R (R Z7773 u31 31) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1150 u31 31),(R Z5302 u87 87),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z7047,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4296,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2228,Z6294,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7260 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4508,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u22 Z1509 22),(R Z5538 u103 103),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2480 u64 64),(R Z6534 u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3465,(R Z7454 u31 31),Z3465,Z3465⟩⟩,⟨⟨Z899,Z4732,Z899,Z899⟩,⟨(R u4 Z1825 4),(R Z5721 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),Z6902,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3691,(R Z7652 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R Z7823 u110 110),(R u68 Z163 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5328,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2076,Z6052,Z2076,Z2076⟩,⟨(R u57 Z2927 57),Z7110,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,Z5450,Z1386,Z1386⟩,⟨Z2275,Z6362,Z2275,Z2275⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7303 u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z645,Z4592,Z645,Z645⟩,⟨(R u32 Z1617 32),Z5568,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6618 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3538,(R (R Z7483 u47 47) u110 110),Z3538,Z3538⟩⟩,⟨⟨Z952,(R Z5216 u87 87),Z952,Z952⟩,⟨(R u68 Z1862 68),Z5789,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z6937 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3739,(R Z7678 u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4228 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),Z5359,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z6114,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2977 121),(R Z7155 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4380 u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1422,Z5482,Z1422,Z1422⟩,⟨(R Z2344 u110 110),Z6442,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7388 u110 110),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4648,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1706,(R Z5658 u103 103),Z1706,Z1706⟩,⟨Z2610,(R (R Z6690 u47 47) u110 110),Z2610,Z2610⟩,⟨Z3577,(R (R Z7535 u31 31) u110 110),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z990 4),(R Z5250 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1926,Z5822,Z1926,Z1926⟩,⟨(R u53 Z2756 53),Z6976,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z7702 u31 31) u47 47),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33988 ok33988)
