import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37956 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 7231952423892539605018) (lf 90117)) (node (lf 56628540137507) (lf 1144026463994478622) (lf 140751448621126) (lf 56628540137507)) (node (lf 1679437) (lf 1026938370301657174) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 855785093665849356) (lf 16040714415) (lf 16040714415))) (node (node (lf 1646737) (lf 112159112134700) (lf 140750106132512) (lf 1646737)) (node (lf 97318524510351) (lf 927853678659469356) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 124807187431444) (lf 14430134467) (lf 14430134467)) (node (lf 2089211) (lf 7231952417295469838350) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 126452897726518) (lf 846773498109362214) (lf 1812127763)) (node (lf 65424633159703) (lf 9298185929530488422446) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 124807187578918) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 855780696156143636) (lf 3326229) (lf 3326229))) (node (node (lf 120409073868939) (lf 126452897808486) (lf 882808893406216248) (lf 120409073868939)) (node (lf 11953940561512800755716) (lf 119854284357686) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227497) (lf 15235530960) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162439) (lf 6789194535126662774806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3359103) (lf 140747823874074) (lf 1597575)) (node (lf 3825541159) (lf 126451354222622) (lf 122060286951512) (lf 3825541159)) (node (lf 130305886822541) (lf 1144052852273938544) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 972891878117277708) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 138547391594540) (lf 8560181050895361425440) (lf 13624270987)) (node (lf 3288719405) (lf 1144031961552699436) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 1022425977131155478) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141422) (lf 1153029266276384782) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12147925139) (lf 1135009369605242938) (lf 140752387883046) (lf 12147925139)) (node (lf 1414197357163397146) (lf 8412553066105004310580) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 23623041056) (lf 1044959919931719728) (lf 23623041056) (lf 23623041056)) (node (lf 3227941) (lf 140750106034196) (lf 3227941) (lf 3227941))) (node (node (lf 103364428988556) (lf 119852807585822) (lf 1044949475108126776) (lf 103364428988556)) (node (lf 98531217821732469624815622) (lf 9371864826031473524794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 936826797213990924) (lf 811083) (lf 811083)) (node (lf 3490135) (lf 999900282412793878) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 102258473943045) (lf 846768000148488224) (lf 1105927)) (node (lf 15637815465) (lf 1135002771930857516) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 124803965747212) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 6789077437138304417806) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370651179753903570950) (lf 1035923580867362862) (lf 8560036937906308562980) (lf 81605370651179753903570950)) (node (lf 3959873587) (lf 6862999539014284247086) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 140754333941786) (lf 135804653068439) (lf 135804653068439)) (node (lf 9408965512754617893054) (lf 936831195797438484) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1677910037) (lf 981897977524863054) (lf 1044938479454978096) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 9298140896832749518900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 107764756799556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 1153040261795479572) (lf 3309873) (lf 3309873))) (node (node (lf 10805772432) (lf 927840484519739422) (lf 140750777450566) (lf 10805772432)) (node (lf 5973286983) (lf 8486529196882861523002) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 8559964867118130970636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440993) (lf 936857584211116054) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598033) (lf 138546786844677) (lf 1153018272367902752) (lf 598033)) (node (lf 26941055082509) (lf 117653515976748) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199944) (lf 1022435872199081998) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577798329) (lf 1153009475066789902) (lf 16577798329) (lf 16577798329))) (node (node (lf 3288473613) (lf 98964972896308) (lf 104466222448676) (lf 3288473613)) (node (lf 11363716797751741415444) (lf 7896044228741662457902) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1794139) (lf 140752723378208) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 7969714097152671875092) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 1026940570868416602) (lf 1153030368069730352) (lf 14563877013)) (node (lf 21475295280) (lf 1144016568389681206) (lf 21475295280) (lf 21475295280)) (node (lf 131407277777095) (lf 15235416254) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 7305631311597431685142) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 139646432886814) (lf 14899871934) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 9298185946023162839116) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999)) (node (lf 3539303) (lf 720660608948895770) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548871) (lf 3539315) (lf 1153022670011826202) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1135020364117164062) (lf 140752388145222) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 8486529214475047567450) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171696) (lf 999900281741705228) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7379454317793767374980) (lf 117656804573228) (lf 972881983854805024) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1035940071326973996) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 124809469132820) (lf 14564352197) (lf 14564352197)) (node (lf 68727329366109) (lf 8560117990604973473806) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 138547525812278) (lf 1153018272770555942) (lf 14161191059)) (node (lf 1515577) (lf 1144009971320356910) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 124809469280294) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 792714904452071444) (lf 3277079) (lf 3277079))) (node (node (lf 12684894363) (lf 138547525812336) (lf 114361961480248) (lf 12684894363)) (node (lf 15369543875) (lf 125351842578486) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 1044959922616074328) (lf 15638257833) (lf 15638257833)) (node (lf 3293511) (lf 7305703369191469744150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 3473791) (lf 6493992592248802672672) (lf 1335443)) (node (lf 7046766629) (lf 139646433361950) (lf 17181687900) (lf 7046766629)) (node (lf 1062962225558880396) (lf 1022399588180606988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 140751448145932) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 810743599364210734) (lf 122059750637600) (lf 1155085)) (node (lf 7583703081) (lf 1135026961187029036) (lf 7583703081) (lf 7583703081)) (node (lf 12618104419007622332438) (lf 124809469149206) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884832141422) (lf 122059750490126) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12147957909) (lf 927853682484691020) (lf 936849889374437424) (lf 12147957909)) (node (lf 105016045559979) (lf 7896125296833490157620) (lf 105016045559979) (lf 105016045559979)) (node (lf 811075) (lf 140754334122032) (lf 811075) (lf 811075)) (node (lf 3211559) (lf 8560172037099036901396) (lf 3211559) (lf 3211559))) (node (node (lf 18144022421519) (lf 138546786959390) (lf 140749837140024) (lf 18144022421519)) (node (lf 127008023060679) (lf 9371873833230728282170) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 6051198665889813790732) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 114361826983958) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 112159246352414) (lf 936839992695898144) (lf 581639)) (node (lf 3154485291) (lf 918833285130780716) (lf 3154485291) (lf 3154485291)) (node (lf 122609439695047) (lf 1022398488803180558) (lf 122609439695047) (lf 122609439695047)) (node (lf 7986798647) (lf 999881590177972238) (lf 7986798647) (lf 7986798647))) (node (node (lf 113811198713999) (lf 1135002772669693998) (lf 7231916400593078714404) (lf 113811198713999)) (node (lf 12148170915) (lf 8412526041208705155118) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1022418281220735008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 1153003977911222292) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 1144027564110495822) (lf 114361961414704) (lf 2214797333)) (node (lf 16980091067) (lf 9371972909123995729972) (lf 16980091067) (lf 16980091067)) (node (lf 130307497435301) (lf 13960183907) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 140752387735572) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 98963563118622) (lf 127557309005928) (lf 11476967587)) (node (lf 7047159881) (lf 1035930176393625658) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 6493974566855176880140) (lf 7584194637) (lf 7584194637)) (node (lf 3539297) (lf 114359276371990) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238686) (lf 7305739403486046912544) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 7516635180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912791167120) (lf 140747018625038) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248755897) (lf 8560027918612425900046) (lf 17248755897) (lf 17248755897))) (node (node (lf 11879456911) (lf 1144013269854748677) (lf 140750240383012) (lf 11879456911)) (node (lf 103915996995749) (lf 837765195719196718) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388745191309338) (lf 1022418281489170468) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 119855828041818) (lf 1044949474571255856) (lf 1269787)) (node (lf 4765294659) (lf 112157702848566) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 127558584090728) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375425) (lf 999887088273063958) (lf 3375425) (lf 3375425))) (node (node (lf 99517145063587) (lf 981886979388424222) (lf 14899724380) (lf 99517145063587)) (node (lf 5302214667) (lf 1144026463994773580) (lf 5302214667) (lf 5302214667)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 8560027925209495666714) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 104463940157466) (lf 286739)) (node (lf 783718705347707014) (lf 1135024762163740702) (lf 1044953874765250648) (lf 783718705347707014)) (node (lf 12249124504285601153036) (lf 1135026961187209306) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958563) (lf 1044938477039058956) (lf 958563) (lf 958563))) (node (node (lf 1812062219) (lf 119855827861548) (lf 140750240350240) (lf 1812062219)) (node (lf 105015105872015) (lf 981897974504865836) (lf 105015105872015) (lf 105015105872015)) (node (lf 14497235140) (lf 1022401787874983958) (lf 14497235140) (lf 14497235140)) (node (lf 1711436586065690716) (lf 103363623223310) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12013756563) (lf 963872583899070522) (lf 114361961332774) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 981883680853508148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610177982670) (lf 103365904982064) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244315) (lf 855785094202720276) (lf 3244315) (lf 3244315))) (node (node (lf 10805747853) (lf 1144052852877934716) (lf 936856486981173304) (lf 10805747853)) (node (lf 15369609413) (lf 1144040757645852726) (lf 15369609413) (lf 15369609413)) (node (lf 909421) (lf 17181728860) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 999895884366217238) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106501) (lf 2953035781) (lf 7231862355198526914592) (lf 106501)) (node (lf 11342766245) (lf 837765192095219756) (lf 11342766245) (lf 11342766245)) (node (lf 1504262753983479878) (lf 1022408384273760268) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1859795) (lf 140752387670028) (lf 1859795) (lf 1859795))) (node (node (lf 9887797121270329483268) (lf 837765197128482862) (lf 8560262115688654241824) (lf 9887797121270329483268)) (node (lf 11879694504) (lf 1135032458745249836) (lf 11879694504) (lf 11879694504)) (node (lf 135804653084887) (lf 1022405086678351898) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358887615) (lf 122055320895502) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84022336846697872777953286) (lf 1026932874152804428) (lf 1153022671488221232) (lf 84022336846697872777953286)) (node (lf 103916399583387) (lf 9371864822732938641460) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 124808529903672) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 1153030366190682132) (lf 3375405) (lf 3375405))) (node (node (lf 1288047087694561294) (lf 837765192095219742) (lf 107764891746372) (lf 1288047087694561294)) (node (lf 127008023109831) (lf 963872582355566650) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 8559955859918876213260) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 140750106050582) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 119855693643806) (lf 846773497706709024) (lf 1630343)) (node (lf 3959775243) (lf 1026919677798285356) (lf 3959775243) (lf 3959775243)) (node (lf 131406606491791) (lf 1022407284896333838) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023639) (lf 6051252710184853962766) (lf 2023639) (lf 2023639))) (node (node (lf 7600842263877932630150) (lf 837768495663366196) (lf 999895885305741348) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 9371756733043346669614) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 138001461280800) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 6125039689778361270292) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 1035945571099918422) (lf 140750240481328) (lf 5972959257)) (node (lf 12819316910) (lf 1144013269855240244) (lf 12819316910) (lf 12819316910)) (node (lf 1062975421309026468) (lf 14899708003) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473719) (lf 1153006177068728342) (lf 3473719) (lf 3473719))) (node (node (lf 12013887651) (lf 112155286749214) (lf 14899707996) (lf 12013887651)) (node (lf 15638012103) (lf 1144016568390123578) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 7231844329804901122060) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 1153040261929697302) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384583) (lf 98959536521221) (lf 8560118000500578123808) (lf 1384583)) (node (lf 25841409253391) (lf 927843783054671916) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151171) (lf 1022399588717477908) (lf 5839151171) (lf 5839151171)) (node (lf 140753998905528) (lf 855780695753490446) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14026940557) (lf 102263507337270) (lf 1153030367264423972) (lf 14026940557)) (node (lf 101716973625493) (lf 8043699246124900122670) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 1022425978070679588) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7969732111551181389844) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845061103626) (lf 1035953267681312868) (lf 1153040263674527792) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 1026933971449659446) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 124808530018374) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522881) (lf 855774099220496406) (lf 3522881) (lf 3522881))) (node (node (lf 1026913085091496068) (lf 1135009369000722462) (lf 1153030369411907652) (lf 1026913085091496068)) (node (lf 13758980291) (lf 1035941171509903438) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 7231916387398939181068) (lf 8523735119) (lf 8523735119)) (node (lf 3506539) (lf 846773497304055834) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 936856484967907354) (lf 1335429)) (node (lf 1035923583015338118) (lf 1144034160575987742) (lf 17181573212) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1135032458745348196) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 140750240186380) (lf 974931) (lf 974931))) (node (node (lf 11476770955) (lf 125353386082348) (lf 8560172043696106668064) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 981902372551442476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14497120404) (lf 1022413882503069718) (lf 14497120404) (lf 14497120404)) (node (lf 1153060609606910140) (lf 114361961136142) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1243006692703223812) (lf 1035930177802911802) (lf 122059750686758) (lf 1243006692703223812)) (node (lf 1531963) (lf 1135006070465806388) (lf 1531963) (lf 1531963)) (node (lf 6241853473) (lf 1022435874480783408) (lf 6241853473) (lf 6241853473)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079))) (node (node (lf 846764701211852940) (lf 102258474057758) (lf 8560181064089500958776) (lf 846764701211852940)) (node (lf 56630151012419) (lf 8043699252721969889338) (lf 56630151012419) (lf 56630151012419)) (node (lf 892971) (lf 5903597691702104670220) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 855785094336938006) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155205) (lf 98964972404766) (lf 738678305993293856) (lf 1155205)) (node (lf 11879653541) (lf 981880382318559276) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945547) (lf 124807321583628) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389566565) (lf 8559955861018387841038) (lf 8389566565) (lf 8389566565))) (node (node (lf 918813498284261508) (lf 981880385204600878) (lf 1044957170078908448) (lf 918813498284261508)) (node (lf 11879645328) (lf 1144040757645852716) (lf 11879645328) (lf 11879645328)) (node (lf 122609976631447) (lf 124809469181978) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773386943) (lf 1153049057485979662) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 963853893275631750) (lf 1135019265209892940) (lf 114361827196976) (lf 963853893275631750)) (node (lf 102816351084699) (lf 963869283820683316) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 124809469427768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 1044949472692207636) (lf 3522861) (lf 3522861))) (node (node (lf 2214846481) (lf 1135002771930857502) (lf 127556101046376) (lf 2214846481)) (node (lf 8486466157489772093574) (lf 8486484160886587736122) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 6789077436038792790028) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 1044939577221775382) (lf 3539291) (lf 3539291)))) (node (node (node (lf 204805) (lf 126452897726494) (lf 7969786161343779700768) (lf 204805)) (node (lf 12550758563) (lf 1144013269854748716) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 103363623280654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17249001705) (lf 7231844330904412749838) (lf 17249001705) (lf 17249001705))) (node (node (lf 1140973581) (lf 927840488210939956) (lf 855785095276462116) (lf 1140973581)) (node (lf 64325255864357) (lf 95665028251694) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384969) (lf 1022435873407041568) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 855771900062990356) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 1135024762902249558) (lf 1153029268558086192) (lf 12416393367)) (node (lf 17047216302) (lf 1026922976333217846) (lf 17047216302) (lf 17047216302)) (node (lf 65427854647335) (lf 17181728956) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309881) (lf 6789122477532624715798) (lf 3309881) (lf 3309881))) (node (node (lf 55528357437477) (lf 125351036895262) (lf 114362498400326) (lf 55528357437477)) (node (lf 14564335817) (lf 981896876469731404) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 999887087601975308) (lf 16980484325) (lf 16980484325)) (node (lf 3408231) (lf 140752387751958) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384581) (lf 9060139052) (lf 114361827065888) (lf 1384581)) (node (lf 11142328842871013457934) (lf 1035930175722176556) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1794259) (lf 1022408384810631188) (lf 1794259) (lf 1794259)) (node (lf 1040507) (lf 792711605917188110) (lf 1040507) (lf 1040507))) (node (node (lf 7674638256168252850316) (lf 117656670355510) (lf 140751448342564) (lf 7674638256168252850316)) (node (lf 828761849185206420) (lf 927837188266770478) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967331803290) (lf 140752723410980) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 1153011674492731412) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 1135032459483644004) (lf 1044957171152650288) (lf 12550627467)) (node (lf 55530505183301) (lf 117655261069366) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1044959921408114758) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 6494001593950499291158) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 981896874993221662) (lf 972891882009591878) (lf 1368103)) (node (lf 14698537163) (lf 8412697199984778100822) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 792710506405560332) (lf 16040911055) (lf 16040911055)) (node (lf 3441009) (lf 792718202986954778) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 936849887898042394) (lf 90119)) (node (lf 56628540203047) (lf 963883575726948382) (lf 1153040265150922822) (lf 56628540203047)) (node (lf 51132458688581) (lf 1035945569556414550) (lf 51132458688581) (lf 51132458688581)) (node (lf 1144045712428351662) (lf 7231952416195958210572) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1384601) (lf 112159246352428) (lf 882809991307231264) (lf 1384601)) (node (lf 105015240155303) (lf 963882476215304236) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 936849887092736014) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 8926396470) (lf 936845490656772134) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 9371972905825460846638) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718605901) (lf 124807321796646) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162391) (lf 7231916391796985692180) (lf 3162391) (lf 3162391))) (node (node (lf 981886983751221386) (lf 1135033558995271782) (lf 114361827262520) (lf 981886983751221386)) (node (lf 13490495683) (lf 1135026961187029046) (lf 13490495683) (lf 13490495683)) (node (lf 13282128667113555558440) (lf 127558584238184) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211591) (lf 846773497035620374) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 3383707) (lf 140752387784730) (lf 1204363)) (node (lf 7046766631) (lf 1135033558256893982) (lf 140751984623704) (lf 7046766631)) (node (lf 1062963875027697860) (lf 16845865059) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 114358605283340) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 138547525812268) (lf 1153030366995988512) (lf 11476885643)) (node (lf 62125695688749) (lf 1026940568519524396) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788998) (lf 124808529625110) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141422) (lf 1153030365788028942) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1220755) (lf 1135009369739460666) (lf 846777896827027504) (lf 1220755)) (node (lf 11585104749883086422042) (lf 8486340042399976734772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520221224992) (lf 140749300326448) (lf 193520221224992) (lf 193520221224992)) (node (lf 3260709) (lf 114361961185300) (lf 3260709) (lf 3260709))) (node (node (lf 103364831641740) (lf 125351036813342) (lf 140751448506424) (lf 103364831641740)) (node (lf 98531217821735768226848774) (lf 8486430117691059191866) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 999877191997177868) (lf 811051) (lf 811051)) (node (lf 3178841) (lf 8560117995003019984918) (lf 3178841) (lf 3178841)))) (node (node (node (lf 122887) (lf 102258473943047) (lf 855775199403229216) (lf 122887)) (node (lf 15637881001) (lf 1144009971319816236) (lf 15637881001) (lf 15637881001)) (node (lf 131406606508239) (lf 124809469067276) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523800663) (lf 855766402102116366) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723237347941498886) (lf 95666438012974) (lf 6789194542823244169252) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 7600869301964008489006) (lf 3959840803) (lf 3959840803)) (node (lf 135804116066455) (lf 1022407286104293408) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067261) (lf 7969669061156398088212) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214797335) (lf 1035941173053407310) (lf 140750106263600) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 9371927873127721943092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132933) (lf 124807724630084) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 1044916484390486036) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 963869282075574302) (lf 118761215983704) (lf 1335331)) (node (lf 7047028807) (lf 1026922977138868282) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 5903651734897633214476) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 999907978994302998) (lf 3473761) (lf 3473761)))) (node (node (node (lf 335897) (lf 138547391594526) (lf 846777895753285664) (lf 335897)) (node (lf 11068532859376786292772) (lf 119852807667756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 941365585509941392) (lf 124804099964942) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577667257) (lf 6493992582353198022670) (lf 16577667257) (lf 16577667257))) (node (node (lf 3288604689) (lf 98965107114036) (lf 114361827098660) (lf 3288604689)) (node (lf 103916265447603) (lf 8043618181331607306286) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398212635) (lf 140754333990944) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 999887088138846228) (lf 3326217) (lf 3326217))) (node (node (lf 12416458905) (lf 1035947769988956250) (lf 972891880533196848) (lf 12416458905)) (node (lf 21475295264) (lf 963882476215304246) (lf 21475295264) (lf 21475295264)) (node (lf 135805324288199) (lf 124809066823768) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 936836693489877014) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 918836583665713182) (lf 127557309022312) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 9371972922318135263308) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047)) (node (lf 3178857) (lf 999887088541499418) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 104466222366746) (lf 155659)) (node (lf 96218610196643) (lf 1144027563506122782) (lf 1153049061244076102) (lf 96218610196643)) (node (lf 59929625468941) (lf 1026940569324912730) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657386792662138928) (lf 8560117989505461846028) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1138699) (lf 119852807585797) (lf 104464342810656) (lf 1138699)) (node (lf 105015105904807) (lf 112157702848556) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564352149) (lf 1044959918052671508) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050675347548) (lf 1153022669206519822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403111059) (lf 139646903238710) (lf 8560118003799113007142) (lf 10403111059)) (node (lf 3825655861) (lf 837768490630168628) (lf 3825655861) (lf 3825655861)) (node (lf 140202699612367) (lf 1044959919260631078) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293463) (lf 999895884231999508) (lf 3293463) (lf 3293463))) (node (node (lf 10403094669) (lf 139646903238768) (lf 104465953423416) (lf 10403094669)) (node (lf 13758963909) (lf 1135032458745249846) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 140752723837016) (lf 15638241481) (lf 15638241481)) (node (lf 3342663) (lf 936845489583030294) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 3506559) (lf 6789140497428692369440) (lf 1597587)) (node (lf 3825606697) (lf 1144052852273938462) (lf 140753059430504) (lf 3825606697)) (node (lf 1062963875027648652) (lf 1022401787203895308) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056419) (lf 8560262104693537964044) (lf 2056419) (lf 2056419))) (node (node (lf 9887652990688889487364) (lf 810743599498428462) (lf 1044949473497514016) (lf 9887652990688889487364)) (node (lf 7583703057) (lf 1144034160575987756) (lf 7583703057) (lf 7583703057)) (node (lf 122610110882003) (lf 138003608682518) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304358953183) (lf 140751448162318) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1482901) (lf 963882479369502796) (lf 828759094633889840) (lf 1482901)) (node (lf 105016045559963) (lf 8043699249423435006004) (lf 105016045559963) (lf 105016045559963)) (node (lf 811043) (lf 103366441852984) (lf 811043) (lf 811043)) (node (lf 3227943) (lf 1153029266679037972) (lf 3227943) (lf 3227943))) (node (node (lf 17044242358287) (lf 139646432804894) (lf 1044957171689521208) (lf 17044242358287)) (node (lf 118211393151171) (lf 8043744288718243676218) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 6493920523659648335884) (lf 1941731) (lf 1941731)) (node (lf 3293529) (lf 103364160094230) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1171591) (lf 113258757996574) (lf 8560036935707285307424) (lf 1171591)) (node (lf 3959791659) (lf 927840484519739436) (lf 3959791659) (lf 3959791659)) (node (lf 122609439694991) (lf 1022399588314824718) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986667575) (lf 1153003977508569102) (lf 7986667575) (lf 7986667575))) (node (node (lf 113811198697611) (lf 1144009971790233646) (lf 936845490522554404) (lf 113811198697611)) (node (lf 12148170899) (lf 8486313017503677579310) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 103364831240224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 936833394820726804) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 981902375437156438) (lf 104465416552496) (lf 3825410069)) (node (lf 16980091061) (lf 1035926877858742324) (lf 16980091061) (lf 16980091061)) (node (lf 1062977070778040516) (lf 15235416252) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522869) (lf 1153049057888632852) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 1135006070465789982) (lf 17181573308) (lf 12013838499)) (node (lf 13490512069) (lf 9298194943326812946490) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 6789122472035066576908) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 122059750555670) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1106053) (lf 139647037456414) (lf 936849888300695584) (lf 1106053)) (node (lf 1433647) (lf 138546787041324) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 140752723230734) (lf 114912656949392) (lf 114912656949392)) (node (lf 15638143161) (lf 1153011674090078222) (lf 15638143161) (lf 15638143161))) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 936856485638996004) (lf 14026940559)) (node (lf 99517816152213) (lf 9297996778346138517550) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584816600607743361050) (lf 103365099675684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 6789140490831622602772) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 1135026961791287386) (lf 140751448440880) (lf 50031738740763)) (node (lf 13356277955) (lf 1135019264605519926) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 138004280098920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408193) (lf 8560009908611962896406) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436579) (lf 1026922976333217822) (lf 17181425756) (lf 125906229436579)) (node (lf 6107521091) (lf 9372081008709192351820) (lf 6107521091) (lf 6107521091)) (node (lf 8523735143) (lf 6789194529629104635916) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 1153011674895384602) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 122058542628890) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1026940568519524382) (lf 140751985573976) (lf 8486285992611741450374)) (node (lf 100344827939107644646129676) (lf 1144034160576168026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 140750105968652) (lf 958547) (lf 958547))) (node (node (lf 2885902347) (lf 125351036813317) (lf 7305793446681575456800) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 1026933971449659436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14497235092) (lf 1022405086409916438) (lf 14497235092) (lf 14497235092)) (node (lf 14020088513050675347548) (lf 1044938477173276686) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161240211) (lf 981886982408585274) (lf 122058542727206) (lf 14161240211)) (node (lf 12416622761) (lf 1026919677798301748) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 124807187660848) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277083) (lf 7231952420594004721684) (lf 3277083) (lf 3277083))) (node (node (lf 12684894357) (lf 95660598984734) (lf 8560172056890246201400) (lf 12684894357)) (node (lf 8412634141899923931268) (lf 138546787516470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 127558584352872) (lf 893027) (lf 893027)) (node (lf 3359055) (lf 8560081966206000955414) (lf 3359055) (lf 3359055)))) (node (node (node (lf 172037) (lf 2953035783) (lf 7305649331493499338784) (lf 172037)) (node (lf 11879653543) (lf 918829986595848236) (lf 11879653543) (lf 11879653543)) (node (lf 1504262753983479822) (lf 1022413881831981068) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1859763) (lf 1153049057351761932) (lf 1859763) (lf 1859763))) (node (node (lf 9731940491) (lf 837765197262700590) (lf 1153040262600785952) (lf 9731940491)) (node (lf 97318457376912) (lf 1144039658134208556) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881943) (lf 103364428587034) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358756543) (lf 140747018567694) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 84023517438318590189256710) (lf 1035940073541779532) (lf 104466222546992) (lf 84023517438318590189256710)) (node (lf 105015911276715) (lf 8486430114392524308532) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859747) (lf 138002669436984) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 972891878654148628) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 927837185984806942) (lf 13960200380) (lf 1318945)) (node (lf 7896134315035445444742) (lf 9298122885732774887482) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 1153002877862707212) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 114361961201686) (lf 3440987) (lf 3440987)))) (node (node (node (lf 139271) (lf 119852807471111) (lf 855780696961450016) (lf 139271)) (node (lf 11745452195) (lf 1035926877187244076) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 1022408384407977998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 6493974567954688507918) (lf 17114783975) (lf 17114783975))) (node (node (lf 927837190414786694) (lf 837768495797583924) (lf 8560081973902582349860) (lf 927837190414786694)) (node (lf 1482805) (lf 837765192095285294) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 1022424878290599968) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 6493974571253223391252) (lf 3514795) (lf 3514795))) (node (node (lf 5973155865) (lf 117656670568534) (lf 7305793455477668479024) (lf 5973155865)) (node (lf 139650796044462) (lf 918836583665713206) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 127555966140515) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 6051252714582900473878) (lf 3506487) (lf 3506487))) (node (node (lf 8338730055520019054755) (lf 113254932594718) (lf 17181409372) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 963882477960216652) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 7305631306099873546252) (lf 8389501005) (lf 8389501005)) (node (lf 3506533) (lf 122055857766422) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646727) (lf 98964972404780) (lf 1153022670414479392) (lf 1646727)) (node (lf 11142049619144025096206) (lf 963872580610506796) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 5839151123) (lf 1022401787740766228) (lf 5839151123) (lf 5839151123)) (node (lf 135255501242552) (lf 7231916388498450808846) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 11879587985) (lf 102263641554998) (lf 972891879727890468) (lf 11879587985)) (node (lf 103915996881045) (lf 918829989012013102) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245001371) (lf 124808529739812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 738671708923527188) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033136959498) (lf 125353251962980) (lf 122057602596912) (lf 10404368998033136959498)) (node (lf 8338874188302428700867) (lf 1035941170838618166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1022435875957178438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 936838892513165334) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 1144016568389681182) (lf 122059750932548) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 9371981930616901648462) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 7305703363693911605260) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 855780696558796826) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 114359544807450) (lf 1138823)) (node (lf 1384489) (lf 125351842578462) (lf 127558248693864) (lf 1384489)) (node (lf 130306155323589) (lf 1144039658134306916) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 1153029266142167052) (lf 974899) (lf 974899))) (node (node (lf 13624254603) (lf 126452897726508) (lf 1153029267484344352) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1026938369496236076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1022418280549646358) (lf 1761367) (lf 1761367)) (node (lf 140754468946108) (lf 104463134851086) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10182836929063844724740) (lf 1035930177937129530) (lf 140751448358950) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 1144013269854765108) (lf 32439015923739) (lf 32439015923739)) (node (lf 23623073880) (lf 124806381666352) (lf 23623073880) (lf 23623073880)) (node (lf 3522847) (lf 1153022669609173012) (lf 3522847) (lf 3522847))) (node (node (lf 87971266199692) (lf 112155286667294) (lf 1153030368606601272) (lf 87971266199692)) (node (lf 56630687948871) (lf 8486421110491804434490) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 6493893502061884063756) (lf 909411) (lf 909411)) (node (lf 3490127) (lf 7231952421693516349462) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1220741) (lf 98965106622494) (lf 8560027928508030550048) (lf 1220741)) (node (lf 12416524453) (lf 1026916379263352876) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 1022425976460066828) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 1153002877996924942) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 981880385338818606) (lf 140752387833888) (lf 1171471)) (node (lf 1466419) (lf 138546787516460) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1044959918455324698) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 5903633724897170210836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117657945956486) (lf 1135019265344110668) (lf 972880885416919088) (lf 117657945956486)) (node (lf 9224227824150620029098) (lf 9371909858729212428340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 1044959920468590648) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359023) (lf 140751448211476) (lf 3359023) (lf 3359023))) (node (node (lf 270367) (lf 98959670804510) (lf 17181425852) (lf 270367)) (node (lf 8486466157489704943750) (lf 981886980865081402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 7305586270103599759372) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 140750240268310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598021) (lf 7516438533) (lf 792721501521838112) (lf 598021)) (node (lf 12550758539) (lf 102258474139692) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 1022425976594284558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17249001689) (lf 936836692953006094) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214731791) (lf 981883683873701940) (lf 7305739405685070168100) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 1135002771930923054) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384921) (lf 124805307924512) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 1144031962022789206) (lf 936857585955946544) (lf 14563877015)) (node (lf 139650796044462) (lf 1035930175722176566) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 17181925564) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 846764700942467094) (lf 3359035) (lf 3359035))) (node (node (lf 55528894308389) (lf 126450682740766) (lf 140750777466950) (lf 55528894308389)) (node (lf 15638077641) (lf 9371927886321861476428) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 8560009903114404757516) (lf 15906676941) (lf 15906676941)) (node (lf 3424615) (lf 1153049058022850582) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646725) (lf 102258474057733) (lf 103364831182880) (lf 1646725)) (node (lf 11142328842871013425166) (lf 102262098051116) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728707) (lf 1022413882368851988) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 999895883829346318) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 119855693643830) (lf 1153040262869221412) (lf 1204243)) (node (lf 846776247694688404) (lf 963865985285799982) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1126020317460381850) (lf 1022413883576811558) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 7969741118750436147220) (lf 3227925) (lf 3227925))) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 140752387964976) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 1135024762163740726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498697) (lf 140752723689542) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260741) (lf 7305658333195195957270) (lf 3260741) (lf 3260741))) (node (node (lf 30239724216359) (lf 1026932871938015262) (lf 114362497597510) (lf 30239724216359)) (node (lf 13893197963) (lf 981902374027870294) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 999895883695128588) (lf 16040911023) (lf 16040911023)) (node (lf 3457393) (lf 999895884634652698) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 999900282681229338) (lf 155655)) (node (lf 88858040197222780681601030) (lf 981897974504865822) (lf 122059078991942) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1135024762163953750) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 7305739392490930634764) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1646745) (lf 113258757996588) (lf 891817190561988640) (lf 1646745)) (node (lf 97318524477583) (lf 981896874993221676) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1022425976996937748) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 828740402936217614) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 9060614198) (lf 999895885439959078) (lf 10403094675)) (node (lf 11437512781245968695318) (lf 1035923579323858990) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389369933) (lf 1022425978204897318) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 936845489448812564) (lf 3211543) (lf 3211543))) (node (node (lf 10805797013) (lf 1144040758250029158) (lf 1044938479991849016) (lf 10805797013)) (node (lf 13758931139) (lf 1144034160575987766) (lf 13758931139) (lf 13758931139)) (node (lf 15638257893) (lf 17181728976) (lf 15638257893) (lf 15638257893)) (node (lf 3227975) (lf 855780696290361366) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1153049058291286042) (lf 1335435)) (node (lf 3288670245) (lf 1144040757645852702) (lf 140752388292696) (lf 3288670245)) (node (lf 936861435992506508) (lf 1022395190134030348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 122059750473740) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 139646903238700) (lf 972891879459455008) (lf 13624369291)) (node (lf 7583703087) (lf 1035947767908483116) (lf 7583703087) (lf 7583703087)) (node (lf 12617969311018801217558) (lf 1022435872735952918) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 210015244730486) (lf 972891878251495438) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12147925139) (lf 1144016568860000314) (lf 855785096081768496) (lf 12147925139)) (node (lf 11585104749883086422042) (lf 837768494254080052) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 140752723509296) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 104463537504276) (lf 3309861) (lf 3309861))) (node (node (lf 18144022454295) (lf 126450682658846) (lf 1153040264211398712) (lf 18144022454295)) (node (lf 98531217821735768159698950) (lf 927843785336537146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 614443) (lf 1152999579327774732) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 1153022669743390742) (lf 3211609) (lf 3211609)))) (node (node (node (lf 188423) (lf 102263641554974) (lf 7231871362397781671968) (lf 188423)) (node (lf 8560118009301034123428) (lf 98959670804524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609573945487) (lf 1044959917515800588) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800631) (lf 7231799294908138962958) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590043142) (lf 95666572230702) (lf 846773497975144484) (lf 81605370723245044590043142)) (node (lf 3959840787) (lf 7896017207143898185774) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 1022408385615937568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249059068) (lf 999881590580625428) (lf 17249059068) (lf 17249059068))) (node (node (lf 3825410071) (lf 113258758275150) (lf 882809992380973104) (lf 3825410071)) (node (lf 12685107381) (lf 8486529193584326639668) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132901) (lf 108864268427334) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391797) (lf 140747421220884) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 981883680853491742) (lf 13960183900) (lf 2617548835)) (node (lf 5973286981) (lf 9298185936127558189114) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 6493947545257412608012) (lf 7584194661) (lf 7584194661)) (node (lf 3490145) (lf 1153030366324899862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 598041) (lf 138546786844679) (lf 855785095008026656) (lf 598041)) (node (lf 90673421184014633310388236) (lf 125351036895276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 941365585509941392) (lf 124809469083662) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248887001) (lf 7969732108252646506510) (lf 17248887001) (lf 17248887001))) (node (node (lf 9731956877) (lf 1135006071070359604) (lf 103365099618340) (lf 9731956877)) (node (lf 101716973740197) (lf 8412553062806469427246) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388745191374922) (lf 1022408385884373028) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3178765) (lf 8560009907512451268628) (lf 3178765) (lf 3178765))) (node (node (lf 14563942553) (lf 1035947770123173978) (lf 114361021202480) (lf 14563942553)) (node (lf 21475229728) (lf 981896874993221686) (lf 21475229728) (lf 21475229728)) (node (lf 135805324288167) (lf 15235530942) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 7969714098252183502870) (lf 3522875) (lf 3522875))) (node (node (lf 88255274414894044026257412) (lf 927843783054671902) (lf 17181573310) (lf 88255274414894044026257412)) (node (lf 5302214723) (lf 1035940071998275660) (lf 5302214723) (lf 5302214723)) (node (lf 8523751535) (lf 936838891842076684) (lf 8523751535) (lf 8523751535)) (node (lf 3211625) (lf 1153009475872096282) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 140750106083354) (lf 286731)) (node (lf 127005338443943) (lf 1026938369496236062) (lf 118761215197272) (lf 127005338443943)) (node (lf 12249124504285601153092) (lf 9371972930014716657754) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792527921200) (lf 1153022669072302092) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1006739467) (lf 119855693643820) (lf 122058542678048) (lf 1006739467)) (node (lf 96218744414351) (lf 1135019264605519916) (lf 96218744414351) (lf 96218744414351)) (node (lf 14161584277) (lf 1130531059751780372) (lf 14161584277) (lf 14161584277)) (node (lf 1711436586065756268) (lf 104466222268430) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013723795) (lf 918836587625283642) (lf 1044938478783889446) (lf 12013723795)) (node (lf 3825655849) (lf 918833285130797108) (lf 3825655849) (lf 3825655849)) (node (lf 140202699579599) (lf 140752723427366) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162395) (lf 8560081965106489327636) (lf 3162395) (lf 3162395))) (node (node (lf 12684845205) (lf 139647037456496) (lf 1044939579503476792) (lf 12684845205)) (node (lf 125907840344261) (lf 1144039658134208566) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 15235530844) (lf 15638241449) (lf 15638241449)) (node (lf 3375437) (lf 7969786155846221561878) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 3539327) (lf 846766900636844064) (lf 1597603)) (node (lf 7046832169) (lf 810743593928343596) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 1022405085738827788) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 140746884349964) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 95666437537838) (lf 140751448309792) (lf 9887797105876965343236)) (node (lf 91882494582086001678942224) (lf 1035953265466703916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 1044959918186889238) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358953151) (lf 999917874062229518) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1237015) (lf 981896877879017548) (lf 999900284157624368) (lf 1237015)) (node (lf 103916399648939) (lf 8412634130898297126964) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876195) (lf 124807187726392) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 7969885233938512265236) (lf 3309863) (lf 3309863))) (node (node (lf 1288047087694594070) (lf 810743593928343582) (lf 140752388030520) (lf 1288047087694594070)) (node (lf 127007486173379) (lf 8412679170193105797178) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056429) (lf 936830095748923404) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 122058408378390) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1237127) (lf 117653515780103) (lf 1153012774809681952) (lf 1237127)) (node (lf 3959808043) (lf 963869282075574316) (lf 3959808043) (lf 3959808043)) (node (lf 131406606491847) (lf 1022401787338113038) (lf 131406606491847) (lf 131406606491847)) (node (lf 2089207) (lf 6493947546356924235790) (lf 2089207) (lf 2089207))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 7969786163542802956324) (lf 783705509597364358)) (node (lf 12550824099) (lf 810743597954924590) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 124807187529760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 1153006176934510612) (lf 3260675) (lf 3260675))) (node (node (lf 5972893717) (lf 1026938371710943318) (lf 122058542809136) (lf 5972893717)) (node (lf 138551150198964) (lf 9371981916323250487348) (lf 138551150198964) (lf 138551150198964)) (node (lf 1062977070778040484) (lf 118759873077336) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408183) (lf 6493947550754970746902) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 1144013269854748702) (lf 122060287737944) (lf 11476983971)) (node (lf 14027399367) (lf 9371981919621785370682) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 846764700271378444) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 140751448227862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1187975) (lf 95666437472300) (lf 828750298540867616) (lf 1187975)) (node (lf 26941189349415) (lf 139646432886828) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 140747018821646) (lf 1728595) (lf 1728595)) (node (lf 140753999036632) (lf 1153012773601722382) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10805715085) (lf 1144013269854748679) (lf 1153029267752779812) (lf 10805715085)) (node (lf 103916265447589) (lf 9371783754641110941742) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388194831515674) (lf 124807187562532) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 999917876343930928) (lf 50031738707987)) (node (lf 13624713411) (lf 1144026463994478646) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 124809469526084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 1153009475603660822) (lf 3440961) (lf 3440961))) (node (node (lf 125906229469349) (lf 1035930175722176542) (lf 17181687998) (lf 125906229469349)) (node (lf 6107521035) (lf 981897975981359182) (lf 6107521035) (lf 6107521035)) (node (lf 7449927759) (lf 846773496364531724) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 8560036932408750424090) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1044939577490210842) (lf 1138821)) (node (lf 1035920284480454790) (lf 119854284357662) (lf 14899871836) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 9372081016405773746266) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 114361961119756) (lf 958515) (lf 958515))) (node (node (lf 9597722763) (lf 125353251864620) (lf 936856485370560544) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 113257214492716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761350267028) (lf 1022407285433204758) (lf 118761350267028) (lf 118761350267028)) (node (lf 141304224653501) (lf 140750105985038) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7748434236364146507923) (lf 1026922978548154426) (lf 140750240399398) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1035926877187260468) (lf 12416622745) (lf 12416622745)) (node (lf 139652943790286) (lf 138001327194160) (lf 139652943790286) (lf 139652943790286)) (node (lf 3359007) (lf 936849887495389204) (lf 3359007) (lf 3359007))) (node (node (lf 12684894349) (lf 98959536521246) (lf 1153029269094957112) (lf 12684894349)) (node (lf 1630279) (lf 139646433361974) (lf 1630279) (lf 1630279)) (node (lf 1007725) (lf 17181728990) (lf 1007725) (lf 1007725)) (node (lf 3408207) (lf 1153018271696814102) (lf 3408207) (lf 3408207)))) (node (node (node (lf 303109) (lf 9060057118) (lf 936838893184253984) (lf 303109)) (node (lf 12416524455) (lf 927837185984806956) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 1022418279878557708) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1728691) (lf 5903624714399380570126) (lf 1728691) (lf 1728691))) (node (node (lf 13758472331) (lf 918829990421299246) (lf 122056528855072) (lf 13758472331)) (node (lf 11879694480) (lf 126451354222636) (lf 11879694480) (lf 11879694480)) (node (lf 119311441649815) (lf 1022425977399590938) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310388959) (lf 1044957168870948878) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84023517546404981246148614) (lf 112159112429644) (lf 882808892869345328) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 927840486801653812) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 1022435875017654328) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 114359142154260) (lf 3440941) (lf 3440941))) (node (node (lf 2214846489) (lf 981880382318559262) (lf 118760008024152) (lf 2214846489)) (node (lf 8486430125394151096454) (lf 9371909862027747311674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 5903633720499123699724) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 104463671722006) (lf 3473755) (lf 3473755)))) (node (node (node (lf 204807) (lf 119855827861534) (lf 7231916398394055458848) (lf 204807)) (node (lf 12550791339) (lf 98963563118636) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 1022413881966198798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783959) (lf 6789122473134578204686) (lf 17114783959) (lf 17114783959))) (node (node (lf 927837190347636870) (lf 918833288956182580) (lf 1153018272636338212) (lf 927837190347636870)) (node (lf 31339638579237) (lf 981880382318624814) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549287205854838808) (lf 1022425977802244128) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3547567) (lf 6789122476433113088020) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 117656804786262) (lf 936856486444302384) (lf 10268893333)) (node (lf 17047216314) (lf 927843783054671926) (lf 17047216314) (lf 17047216314)) (node (lf 57731273252903) (lf 127558584074344) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 6125039690877872898070) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 117653515976734) (lf 17181687996) (lf 1351717)) (node (lf 14564270277) (lf 9298122895628379537484) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 936836692818788364) (lf 8389500973) (lf 8389500973)) (node (lf 3539301) (lf 140747555438614) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1187973) (lf 98965106622508) (lf 104466222415904) (lf 1187973)) (node (lf 11142328842871013457958) (lf 981886979388424236) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107586579) (lf 1022405086275698708) (lf 6107586579) (lf 6107586579)) (node (lf 140753059381432) (lf 936845489046159374) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14027071633) (lf 112159112134710) (lf 114360215896100) (lf 14027071633)) (node (lf 846777897163571364) (lf 9298077843139431333934) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126021967331868874) (lf 124805576359972) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 999889287162134548) (lf 3260687) (lf 3260687))) (node (node (lf 12550627475) (lf 125353386180708) (lf 1044931877553274928) (lf 12550627475)) (node (lf 1613893) (lf 113257214492726) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 124807858061382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 999889287296352278) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682161262724) (lf 927853678659469342) (lf 140751448604740) (lf 1026919682161262724)) (node (lf 13758980235) (lf 1135020364117442638) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 936845488911941644) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 7231916395095520575514) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1044949473094860826) (lf 1204359)) (node (lf 2751782949) (lf 1135032458745249822) (lf 17181688016) (lf 2751782949)) (node (lf 114912724033677) (lf 1135033558256975974) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 8560181039900245147660) (lf 811091) (lf 811091))) (node (node (lf 10403045515) (lf 8926396460) (lf 936857584882204704) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 117655261069356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 103364160151574) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105000063164) (lf 122058542530574) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1243022085866012676) (lf 102263507779642) (lf 1153040263003439142) (lf 1243022085866012676)) (node (lf 1414197357163462698) (lf 7527109350565335220276) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 193520221224992) (lf 122057602654256) (lf 193520221224992) (lf 193520221224992)) (node (lf 3178789) (lf 114361826967572) (lf 3178789) (lf 3178789))) (node (node (lf 103364831690900) (lf 113254932512798) (lf 114361558073400) (lf 103364831690900)) (node (lf 98530627489893313900199942) (lf 918836586081779770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 6789041407241773760524) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 936849887629606934) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1351813) (lf 8925921310) (lf 1153011675298037792) (lf 1351813)) (node (lf 15637749925) (lf 1035923578652311596) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945543) (lf 124808529543180) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852564533) (lf 5903633721598635327502) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863667727) (lf 1026916381478387758) (lf 1153049058693939232) (lf 43433863667727)) (node (lf 3691421747) (lf 139646433361964) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 1130531060154433562) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106302) (lf 6493929535256949604372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117657878806662) (lf 1144026464598868044) (lf 103365904924720) (lf 117657878806662)) (node (lf 9224227824150620029082) (lf 8412697181293080428596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 140754334187576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408175) (lf 999917874464882708) (lf 3408175) (lf 3408175))) (node (node (lf 270361) (lf 837768490630152222) (lf 114362364166212) (lf 270361)) (node (lf 1646665) (lf 9298140900131284402234) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 936831195260567564) (lf 2056395) (lf 2056395)) (node (lf 3375457) (lf 936856484699471894) (lf 3375457) (lf 3375457)))) (node (node (node (lf 204817) (lf 7516438535) (lf 999895885037305888) (lf 204817)) (node (lf 837765199679471754) (lf 112155286749228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 891790799799894030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17249001657) (lf 720654011879129102) (lf 17249001657) (lf 17249001657))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 936849888569131044) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 7527109347266800336942) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777865) (lf 124809469231136) (lf 1777865) (lf 1777865)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 1144031962157006934) (lf 7969885249331675054128) (lf 10805780629)) (node (lf 3825606689) (lf 102262098051126) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 124807724646468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 855771900197208086) (lf 3391803) (lf 3391803))) (node (node (lf 55528894341157) (lf 7516635166) (lf 118761216000088) (lf 55528894341157)) (node (lf 15638143177) (lf 8486529206778466173004) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 1153009474932572172) (lf 16980484301) (lf 16980484301)) (node (lf 3457383) (lf 6493974574551758274586) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1253521) (lf 102263507337260) (lf 122058408460320) (lf 1253521)) (node (lf 11142328842320922066958) (lf 1135009369000722476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728659) (lf 1022418280415428628) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 8560081961807954444302) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 119855827861558) (lf 1153049058962374692) (lf 1543675923)) (node (lf 846777897163456660) (lf 981880383795314734) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224371956382669815962) (lf 1022418281623388198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 6789194534027151147028) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 1144039658738401380) (lf 1153049059767681072) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1144031961552699446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 124809066971224) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293509) (lf 999890386807996438) (lf 3293509) (lf 3293509))) (node (node (lf 56628540153895) (lf 112157702848542) (lf 122059750948934) (lf 56628540153895)) (node (lf 14698504387) (lf 9298140915524447191126) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 8560081960708442816524) (lf 17114718415) (lf 17114718415)) (node (lf 3482023) (lf 8560081968405024210970) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286727) (lf 3424627) (lf 8560117997202043240474) (lf 286727)) (node (lf 88859811084653856798556166) (lf 113257214492702) (lf 140750776664134) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 1144031961552912470) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992432) (lf 936849886958518284) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1646761) (lf 117656670355500) (lf 114361961283616) (lf 1646761)) (node (lf 105015240155279) (lf 1026932871938015276) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 124808529608724) (lf 14698569875) (lf 14698569875)) (node (lf 2072701) (lf 999900281875922958) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 138547391594550) (lf 8560081975002093977638) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1135002771931398190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 124808529756198) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 7969786154746709934100) (lf 3227927) (lf 3227927))) (node (node (lf 10805797005) (lf 138547391594608) (lf 140750106329144) (lf 10805797005)) (node (lf 125907840311491) (lf 1035953265466703926) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 124809469689944) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 7231916392896497319958) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 3441023) (lf 6125057710773940551712) (lf 1597579)) (node (lf 3825541157) (lf 138546787516446) (lf 1153049062452035672) (lf 3825541157)) (node (lf 1062963875027697804) (lf 1022398488668962828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 1044949472155336716) (lf 2023635) (lf 2023635))) (node (node (lf 7453250302387237781643) (lf 139647037456428) (lf 114359947460640) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 119854284357676) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788950) (lf 122055857823766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210015244730478) (lf 114358739501070) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 1253525) (lf 1144016568994218042) (lf 7231952435987167510576) (lf 1253525)) (node (lf 105016045559987) (lf 9371783757939645825076) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 140749300523056) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 1044939577087557652) (lf 3162407) (lf 3162407))) (node (node (lf 18144022454287) (lf 7516553246) (lf 1044936275599786040) (lf 18144022454287)) (node (lf 118211393167559) (lf 9298086856935755857978) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 5903624713299868942348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227993) (lf 104466222333974) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 112159112134686) (lf 7305658338692754096160) (lf 319495)) (node (lf 1400875) (lf 837768490630152236) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 140752723214348) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 96216999387275) (lf 1135002772535476270) (lf 855780697229885476) (lf 96216999387275)) (node (lf 12550840499) (lf 8043591159733843034158) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 1022413883174158368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 8559964871516177481748) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 1135020364855738446) (lf 891817191635730480) (lf 5972893719)) (node (lf 139100906021045) (lf 1026919678603984948) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 124807858847814) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 1044957169273602068) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 1026919677798285342) (lf 14899871932) (lf 11208532131)) (node (lf 7047028805) (lf 9371972912422530613306) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 6051252709085342334988) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 972891878788366358) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 138547525812254) (lf 7231952427191074488352) (lf 598057)) (node (lf 11068532859376786292748) (lf 126450682740780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912791199888) (lf 1044959917650018318) (lf 114912791199888) (lf 114912791199888)) (node (lf 17248886969) (lf 999889286759481358) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805715087) (lf 1135006071204577332) (lf 140750106165284) (lf 10805715087)) (node (lf 101716973740181) (lf 8486340039101441851438) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388745191374874) (lf 1022413883442593828) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3195149) (lf 1153009475469443092) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 119855693824090) (lf 122059750768688) (lf 14564139161)) (node (lf 1597507) (lf 1026932871938015286) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 16846143678) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 720658409925640214) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608580) (lf 963872580610506782) (lf 140751985426520) (lf 88255274414894044227608580)) (node (lf 6107553867) (lf 1135019264605814860) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 999889286625263628) (lf 7584211023) (lf 7584211023)) (node (lf 3260777) (lf 936838892781600794) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 114361961234458) (lf 548875)) (node (lf 127005338427555) (lf 117655261069342) (lf 122060287901784) (lf 127005338427555)) (node (lf 12249124496039062568972) (lf 1035947768579670106) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 114361826902028) (lf 974965) (lf 974965))) (node (node (lf 1812045835) (lf 119852807585799) (lf 1044939577892864032) (lf 1812045835)) (node (lf 105015105904783) (lf 1144026463994478636) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564237461) (lf 140754333892628) (lf 14564237461) (lf 14564237461)) (node (lf 1711436586065756252) (lf 114361826918414) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14161207443) (lf 927843786880041018) (lf 140750106181670) (lf 14161207443)) (node (lf 3825639449) (lf 927840484519755828) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088654) (lf 1022418282294476848) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195163) (lf 1153018271562596372) (lf 3195163) (lf 3195163))) (node (node (lf 12684845197) (lf 1144052852743716988) (lf 140750240546872) (lf 12684845197)) (node (lf 15369576645) (lf 126451354222646) (lf 15369576645) (lf 15369576645)) (node (lf 1049465172316979368) (lf 16846143580) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 792716003963699222) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 9059942405) (lf 855774099891585056) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 95661135872044) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 1022407284762116108) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056371) (lf 1044957168736731148) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 95666571755566) (lf 999917875270189088) (lf 81000834017446539126980612)) (node (lf 97318457376912) (lf 125351842578476) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881991) (lf 140752723296278) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358887647) (lf 1153040261392826382) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 47832447049751) (lf 981896878013235276) (lf 8560118009296671146032) (lf 47832447049751)) (node (lf 103916399648923) (lf 918833287546896436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 124807321944120) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 8560181044298291658772) (lf 3326247) (lf 3326247))) (node (node (lf 1288047087694594062) (lf 95661135872030) (lf 1153049060304551992) (lf 1288047087694594062)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 7969660049559096819724) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 1044938477710147606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 117656804573214) (lf 6789194540624220913696) (lf 1368199)) (node (lf 3959775267) (lf 981883680853491756) (lf 3959775267) (lf 3959775267)) (node (lf 122609439662223) (lf 1022405085873045518) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023655) (lf 1153006176531857422) (lf 2023655) (lf 2023655))) (node (node (lf 927820697673220230) (lf 98965106638900) (lf 792723700545093668) (lf 927820697673220230)) (node (lf 12550824083) (lf 9297969756748374245422) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 124807321747488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 3825475609) (lf 1035945570965700694) (lf 1044939578966605872) (lf 3825475609)) (node (lf 140200551866543) (lf 1135006070466281524) (lf 140200551866543) (lf 140200551866543)) (node (lf 1044961022799544484) (lf 12617277532) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424567) (lf 8559982887014198624278) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 102258474139678) (lf 140751985410136) (lf 12013854883)) (node (lf 14564270279) (lf 1135009369001164858) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 855771899526119436) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 999917874599100438) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253511) (lf 95666571690028) (lf 999900283083882528) (lf 1253511)) (node (lf 26941189316623) (lf 918836583665713196) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 140754333843470) (lf 6107619411) (lf 6107619411)) (node (lf 140753999036600) (lf 846773496498749454) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11879456909) (lf 1144013270459334708) (lf 936857585150640164) (lf 11879456909)) (node (lf 103916265447573) (lf 7896125293534955274286) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066955) (lf 124807321780260) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 936838892378947604) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707979) (lf 1144034161180262490) (lf 8560262124484747264048) (lf 50031738707979)) (node (lf 13624729795) (lf 981897974504865846) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 140752723673156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 6789140491931134230550) (lf 3473729) (lf 3473729))) (node (node (lf 810740302977712260) (lf 102262098051102) (lf 140753059168360) (lf 810740302977712260)) (node (lf 13893214411) (lf 1026933972255146062) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 855780695619272716) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 1153012774407028762) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 140750240301082) (lf 1204357)) (node (lf 1035923583082487942) (lf 1135026961187029022) (lf 127557308317788) (lf 1035923583082487942)) (node (lf 114912724082829) (lf 9371981942711529554020) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1044939576550686732) (lf 974947) (lf 974947))) (node (node (lf 10403029131) (lf 125351036813319) (lf 999906880153747488) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1135020364117164076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14094467220) (lf 1022408384944848918) (lf 14094467220) (lf 14094467220)) (node (lf 140754468946156) (lf 891817189354029070) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1220629) (lf 1026922978682372154) (lf 114360350113830) (lf 1220629)) (node (lf 101716906541208) (lf 98963563135028) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652943757518) (lf 124808529838128) (lf 139652943757518) (lf 139652943757518)) (node (lf 3408159) (lf 999900282278576148) (lf 3408159) (lf 3408159))) (node (node (lf 12684796045) (lf 3624239134) (lf 936857586492817464) (lf 12684796045)) (node (lf 47834058006599) (lf 7896125300132025040954) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 140753059471464) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 846777895082197014) (lf 3440975) (lf 3440975)))) (node (node (node (lf 565253) (lf 95666571690014) (lf 7969732118148251156512) (lf 565253)) (node (lf 15637749927) (lf 963865983540641836) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 103363489062924) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126035161941164210) (lf 999880490666328078) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 13758505101) (lf 918829990555516974) (lf 140748226527264) (lf 13758505101)) (node (lf 97318457376912) (lf 1135033558256893996) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631495) (lf 124808529657882) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310257855) (lf 140752387686414) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83573018345606) (lf 112159246647372) (lf 891816092124102704) (lf 83573018345606)) (node (lf 105015911211163) (lf 9371873829932193398836) (lf 105015911211163) (lf 105015911211163)) (node (lf 64328477483045) (lf 124806918537272) (lf 64328477483045) (lf 64328477483045)) (node (lf 3457325) (lf 122059750539284) (lf 3457325) (lf 3457325))) (node (node (lf 2214846489) (lf 95665028186142) (lf 12752224348) (lf 2214846489)) (node (lf 8486466154191170060422) (lf 8412697184591615311930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 6493929530858903093260) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 122058542596118) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598023) (lf 125353386082334) (lf 936845490254118944) (lf 598023)) (node (lf 11745452171) (lf 1135006070465789996) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 1022418280012775438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577781975) (lf 855771899660337166) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 918833289090400308) (lf 846777896021721124) (lf 1187857)) (node (lf 31339638464533) (lf 1026916379263418414) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777879) (lf 124808529707040) (lf 1777879) (lf 1777879)) (node (lf 3383707) (lf 846764700808249364) (lf 3383707) (lf 3383707))) (node (node (lf 10805780631) (lf 1135024762768031830) (lf 8560172052492199690288) (lf 10805780631)) (node (lf 139650796044462) (lf 981886979388424246) (lf 139650796044462) (lf 139650796044462)) (node (lf 61029808136231) (lf 17181409379) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211577) (lf 6493974572352735019030) (lf 3211577) (lf 3211577))) (node (node (lf 55528894275619) (lf 119852807667742) (lf 140753059151976) (lf 55528894275619)) (node (lf 15638012101) (lf 9371909871923351961676) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 7969714092754625363980) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 1044957169407819798) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253509) (lf 8925921324) (lf 882808891795603488) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 1026922976333217836) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1761491) (lf 1022407285298987028) (lf 1761491) (lf 1761491)) (node (lf 1024123) (lf 7969786151448175050766) (lf 1024123) (lf 1024123))) (node (node (lf 14027202705) (lf 113258757996598) (lf 1044949473765949476) (lf 14027202705)) (node (lf 846777897163571348) (lf 9371864819434403758126) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1126021967331868826) (lf 1044959919126413348) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 8560027921910960783380) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 1135032459349426276) (lf 140749300269104) (lf 14698111123)) (node (lf 55530236715075) (lf 1026938369496236086) (lf 55530236715075) (lf 55530236715075)) (node (lf 1908841) (lf 124809469542470) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1153011674626949142) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682362613892) (lf 963882476215304222) (lf 140752388128836) (lf 1026919682362613892)) (node (lf 13893198019) (lf 1144027563506401358) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 7969786150348663422988) (lf 17114718439) (lf 17114718439)) (node (lf 3408241) (lf 936845489851465754) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 140751448260634) (lf 1335431)) (node (lf 3288670247) (lf 1144039658134208542) (lf 140753059315816) (lf 3288670247)) (node (lf 130306155323533) (lf 1144040757645934694) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 1153030365653811212) (lf 811059) (lf 811059))) (node (node (lf 11476787339) (lf 9060614188) (lf 7969885240535582031904) (lf 11476787339)) (node (lf 1450033) (lf 1135024762163740716) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 124807321665558) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 140750240202766) (lf 2089087) (lf 2089087))) (node (node (lf 1243022086067363844) (lf 102263641997370) (lf 140748629180454) (lf 1243022086067363844)) (node (lf 1414197357163462682) (lf 7600896326860307644468) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 23623073824) (lf 124809469362224) (lf 23623073824) (lf 23623073824)) (node (lf 3195173) (lf 1044938477575929876) (lf 3195173) (lf 3195173))) (node (node (lf 103364831690892) (lf 117653515894814) (lf 122059750834232) (lf 103364831690892)) (node (lf 98531217785703672605851654) (lf 9298077849736501100602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 855762003921321996) (lf 909355) (lf 909355)) (node (lf 3473751) (lf 828744800982728726) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1613957) (lf 9060139038) (lf 6789149504627947126816) (lf 1613957)) (node (lf 12416589993) (lf 95665028186156) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967751) (lf 1022435872064864268) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 6493929531958414721038) (lf 2023543) (lf 2023543))) (node (node (lf 81604190059559036492267526) (lf 1026916381612605486) (lf 6789149506826970382372) (lf 81604190059559036492267526)) (node (lf 3959857203) (lf 1144052852273938476) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 140752723329050) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099733975230) (lf 6789077440436839301140) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253401) (lf 963883579015348302) (lf 122058408591408) (lf 1253401)) (node (lf 9224227824150619963546) (lf 981883682330198068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598382910851810972958756) (lf 12752224355) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457327) (lf 8560262109091584475156) (lf 3457327) (lf 3457327))) (node (node (lf 270353) (lf 918833285130780702) (lf 140750643232836) (lf 270353)) (node (lf 4899528773) (lf 9371927876426256826426) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 999881590043754508) (lf 1663147) (lf 1663147)) (node (lf 3408225) (lf 999906879482658838) (lf 3408225) (lf 3408225)))) (node (node (node (lf 335889) (lf 9060614174) (lf 8560081971703559094304) (lf 335889)) (node (lf 24741897609229) (lf 113254932594732) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858316945) (lf 124808529559566) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577798361) (lf 999887087736193038) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214731789) (lf 98963563118597) (lf 8560118002699601379364) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 7600896323561772761134) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777817) (lf 1044959918857977888) (lf 1777817) (lf 1777817)) (node (lf 3260681) (lf 936836693355659284) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 1026940570734198874) (lf 8560181059691454447664) (lf 12416393365)) (node (lf 175925618933792) (lf 1135009369000722486) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563297027211302) (lf 124807858864198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 7231844335302459260950) (lf 3440955) (lf 3440955))) (node (node (lf 88253503491431971867082756) (lf 138546787041310) (lf 13960200284) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1026932872743518284) (lf 1663051) (lf 1663051)) (node (lf 138554371768524) (lf 6493992581253686394892) (lf 138554371768524) (lf 138554371768524)) (node (lf 3506535) (lf 855771900465643546) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1384593) (lf 102263641554988) (lf 1044938478381236256) (lf 1384593)) (node (lf 105015240155307) (lf 1144016568389681196) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 103364025933844) (lf 14698602707) (lf 14698602707)) (node (lf 2072827) (lf 1153018271159943182) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 125353251864630) (lf 6789194543922755797030) (lf 1812111379)) (node (lf 31339772698647) (lf 9298140893534214635566) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869901) (lf 103365233893414) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 846773496901402644) (lf 3293461) (lf 3293461))) (node (node (lf 120409073868947) (lf 126452763590758) (lf 104466222612536) (lf 120409073868947)) (node (lf 11953940561512599404548) (lf 1026940568519524406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454227529) (lf 15235416156) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 1153012774138593302) (lf 3342661) (lf 3342661))) (node (node (lf 30239724199971) (lf 1135019264605519902) (lf 1044949476047650886) (lf 30239724199971)) (node (lf 14698504331) (lf 9371927891819419615318) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 1153018271025725452) (lf 17114718383) (lf 17114718383)) (node (lf 3506545) (lf 1153018271965249562) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p37956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc6293855ea65f14bc2fc83b10cae15d2996d2fd0d214cae1a786bca65308dc118854c8fe314bc29982128fd71fc42d3473d8dae1fac2d342758b4e09d43f688170e791fc63f884e50f6f1b4c3db469d8d0a1a72993c5d30a064c9633c93210d164c8e40986d70f5e208491c532187ce17c433c860f0c261a8423384e4a63f205c3d8531d87fe4c6e1fe802e87e30fd41f8802e88cf119c3d85319859e00ba98bc5cb10421b5c3fa9315854e181a3edc7db104d4c4e2988533005d4c4632186a08f1f1ff43c7530f8c0e4c3640a88170fed4366117822921b14c2e92787f4a61311dc265469d86921a72983c8250da21ec441086d71026140c345861309c94c162f286a0a6070a9c30453018a5a17642a652ff84aa0a6297ed2eb10411f6e40687daa5f709241518274a4b349642d352f98736157a97bc16b1fc54bd63fe87eea5e70b0418e52f18b4a10ca350c6790d414bbe27284110f1b1ebc411878ca5db1ebc975c82310254ba63fe873ea5cf08442fd8214a5cb013c10885fb253d4b8e3f986dea5c30dac1da52df807a08c40e381f28213013c11982830421041e08481070c6d4b76163833aa5b718a431a84c4895712ac2588636a5b34b64827822f20bd4b66115822d20e14b5e85283c921554b5601d815f011115a629785690b814b4e0e381f0a5a301441b783ef07654b3e84283c3211d4b1696290aaa59b176c2c752cba59642841df9098a5970f0c1e39092a59311241b783b2a58f0a2c19b81cd04b94b161e39094a45f48bc96183b9076e10f41b58422a5870f2c1e68422a45f112491752c182ce0f7495c52bf8bf20fbc2e052bda57a412c10e903aa57b088c1149026a56b013c95a52bb845a08a481452b9809e08d404452b786a217fc1aa4001801a000411381dea56b085401683b6a56712f425b8636a5630f34957c43d08d14ab602883d101114aae85c86b321794aa677386b31dc54a9e82e86b320c14a9629786810ca618da951c18503120bea38fc8110e3d00660278018a53f08c494f52a182c6070294fc04f038e085294ec0ef01e2415a94dd0ab0cce42b200cc215003202223c0c80f0f014a6633b875b0ec61b5c36988130f6e4a5e27384e90c26165c34944eb8c4213aa94ac67f0bb21a62949c6790c8a1aa2948c3db01114a3e40986d70eb6200c18e85a30c45164e2c985990c460c74946c807101a1d7a945c60108b94a26411875aa50f48d428d528590461ef2233c6d110491186230808108cd48c691884fca50719e42f9824d0d4e49d419052658a4a18f42e89264a5030b1c17d527f8cfe1a7293dc51b081a13441ba84908a9714b42a54325864a288293cc47924bf1a0c1f984faa49317c435352478cf21a9291cc6790be20f9c350861909c948de33f8be58bba1a72192c3250f6e1b4c91c4325983e497c1928c1d0cfe1a7460f925f246e303c1928c1d0cfe19e42d885dd17ca0f8c27f84e902d205ac5e49247068148de1928c1d0cfe19e434e869b0b5216ac2d79237156a2c140dd9249054249be416877186ca1b5636a8770a47320ac93c5235a49e1ef23aec12f03590c9633c923517920c9436b88130eb9300e3419238864b19e43ad88210d4a1a9c30d86430b3e17c4601832517e205a40b58c0f24831a0c93752358cf248d440986d71042490291ad27b0cf249fc91a52698a5a0e442a852358cf248d493481692502183c30986a5104a05f43688c0f0f62139a91ac685068216fc55a924d0a0248d460752818cf205a4934868b0b22165c353882502fa1b4460787b109d149fe163833506662d2c31d868f0d0a14042828c0f17ca0fcc91d527d8c761754346527b8cf249ec12a8b05156a17cc2ea86a710421b5c409927d058e2d2c31d868ca4fb1a1419e9269249949ee3428679067e0cec16392411696208431d86d710261a3c934c50124d1497e60f925f0cfe1a0c3428c1d181e2f24936c16b24e1497e60f867924da2f2493d86d710260d2460e925f0a0214146078be507e605f491a525fa4be1a4293dc82124f3307c33c9240a4db19e49368c1d24f2204c36b875b10421a94353861b0b3e0c7293cc6790ebb49dc41286d10eba49e430a831d04962ad293cd25f0d1949de33c9276a4e319e493886d71026498c3ae86d1104a49de35286a70c1e16443465263863e18549315275904a49ce40b875ca4e319e43ad8821063e186c352526d8cf249b43ae87630da21b4c41287b70cf21a9435386190c8616742f88c0317e249c42768c0f247311fc1fc9238a4e305a40b58c0f24df11fc1fc84faa4db0d2c55a8b4b049649ae15f831ca4d305f460752678a4a49960ee8540a4c70c842cc868ca4c319e43d787b10dae1b4440988250d161644350525f8baa2ad292ec6790be60924351925b8b4e209492cc8170fd9495e1668214a4ab19ec0b58320a4a70a842f983610d4649463b4924f90462082926c5d50d21492e09582f6a49317cc35352478cf6307c92088210dae1da45c782c716962884922c1bb24870c2c1b15241971e48fe32286a4a47b1b4c41552378cfe48dc5e482550b821a540be923b89f618d41a052378cf248ec3689236a47719e433f88250d4a1a9c32185f118062fc423f92398a0e13d291bc75d0cfe2ad4125832102d248d623c84faa46713ec918c485090e00ba917c36f077548b603e80830571) (ReplayFast.packedGroup 6 0x2da28f7c35923dd5116340864d0d7651142859455170214048bb544595b22de45c789dd07722dd405e839b1d4635eca2280d4a8ab2b641508a68a89f2e4ca27857728aa01fc10b944d28a551562bb8b8f16f2191c56c85ef0a4e19dca28944d172a50a441487fd0fba157c1ca945304320094066845707f20fbc5c0930716d1514e1ac9114a8a32b645bc8b8f13ba0ee45ba80d3017a0e6c75146c78d8e004aa27c577172650fca26944986b24542a1fc5770cea13445c7855516f2191c56c867713ba09bca268b952852209c415880d0f8e1e7438c84a308da11bc5c0919ba3365124a1f86830366039c0d78ea31d6e05a496484faa337466c0e0943f86ba428c730943f21755136326866ea3373a2c8cd80cd004e0edaa25c0e320d55126745919b0772113c8d65447819a511604f944381421702a20ceb9034e4092a1fc44f077150f6a1e82a5054e2902a1ecb0705422aeaa1dc3b70a620dc431b54398c6e04549ff44818b76096c12c86370902120c01753ff8b7616e40539312a47b440489182ff1f05436e840918706ba450a85fc1a3033a025c05c479b86164ffc0ee90db0aaa42fa2aec5eb0ab91aa633c85f108661aa491e879aa86f03ac21d9432a86b189433654338142033aa18c04b009e0a5aa17c67b0cfa2ef2a16c5d103ba098aa15c051098d50a62f786410d51509e1f08432a84b3a7c1379114a847194426b8670a79f009c1fd93cea843135c263541f82b60564338541d8c52506e336866f2833059c18b541788f218daa02c071003e07ca7f0cfe11ece06ac72e538189ba19b23b2c7650ee650129adc67726b5148e2918815a70220529b2c5f3237319dc8dc475ba6ca1d6aa0ac5250f961d0c29e82db0aee0c2433754138c721734346c6770d195046326932aa6e31d2439bc7fd0e6d32066408ced05ae34b239dc03b007a4a021afc35f26e21ceaa07d25106c54e3e01d803903354bae12692f28d1f19dc347526b849a49aa8dcc68d25d64e3a8d8d1b123711e663fe8798a36314e48d8540d83760d8a9add35b0eb5502e40f86d506c14ffe0ee93fea7fb07749fe540985a218daa03c67d049a0c72a02c82d2665500e31a8496a80300ec01e82c7068a0bea9ffc5d10a4a18f415e830b0a7a0b6c3e8c7d10ffa1d229fec63d0a4a174415082490a7a098c3e7880d0e694fee15e830b06054a369468622a7f3208c39d53f7843a342a9ebd3d700d14fd6140828706854fce03493d701614fc69448768a7df189c01d803f092d25ae4b593ed88f2125a3d7c7af10461ef428d478d8f1a10329f5c07500f20aba9f4c4d709894f9e3fe87d0a65b140499653e58bd6156a36ec80b0dba01a29ddc0692776077a9eac6390b9a149417c81d527aa14f29f1c7cf101a20629f0c15901114f7e14182128e07203c38153dda7261ed29e1c1632785201640b88050c454f6e28093248dbf1b7c03446f990221be29ecc06901564f5e37386daa7ab1f3c40688190d19338e1ae8ce2a7a703f409953d182b604da9e7c3b708b94f3618288270e9f20343a753cb8c7a201e40688070c451d1640b87448f4f202c3d346ef901e1bba9e4c6410bd6115c1ca86a90fb6156a9e3c24b25e51b9e40886e6a78b05949e1c0f301114f061ec866ca77f03d404453bd89be19c24b0c96112be02229ddc71f0db54ee69c987488dbf1b7c08c87f30df91c864058720a76f03ac04453b5a4a20d829d9c16701114ec61258320a75f05140a984a6a75b0c849d384eca7570dc41b58490a75303d40e0808508d14cae34085ff26554e9e3b287730f714e9634086530bee1af29d1c51f250b4a143d7537b8c964dea34bc6830d2d4e8633f86968d4f19ec353539f81e607029cec80d0f394e6e23c84f48fdb179c2d387ed08614e663e3879aa72f03dc04453958ee61d929c9c7fd0fb94bd62d392f50ec14e461508278a71f20843ad86a38cf21a8c30d831ca71b4a2440952f38cfa4bca275c67d02d6495418f85a509d54e2e23784e4a71319f40b584e8a70f471489e938581ee11ac04382b88daf1ebc0dd86d70f7a147a9c1d3130b814e0640b87bea6331a141a785ff0b8213cc1ff83fd26320d0a3c9c8230f254be629392f8a6ff03a40675319859a4c629bec5b90c6213ea9bdc12f060d4de61cd855aa6ef0b342489375870a00ba9b9c5790c0d4dc64118768a6df0a841b2536d87de108a9b5c3d701114da63429233068248ec16682cf26392f961a4868517c91c36407870ca5c74b8c03452338d0a16fc12c825b24651fb63f688170f291d663dd8758a6cf11bc25353658dae1cc29b1c7ef0b4d4d8632a86baa6bf0e6c90446a58cee190c352531b8d0a18d416682cf263613f29aec68509ee18d41a146d18da22052983c67b07c6174c983535b8dae204c346535984aa17029abc68504aa0d3c2ff86c10c520d0a9aac39108454d4e31a8492a6a31da41b2534f90461eba9a6c6790d4d4d2e0dd851ea6930d24342869aa68f19dc2ea82a10d224d161b29343902a205c3b55341a50a1e4a94bc12f1f6d1f1633b8821104a1b5c36888130f624a5a369c6d30f894cfe085813ca67b1794949532d8baa4cb435042b588f611f401742b1856a01fc158533b8f5e1b5c266c7f50c11131e2668627098d4ce62f99292a66f0fec1fb802ea66b19e434592fd266719e432085eb0d45)) (q (ReplayFast.packedGroup 6 0x120c09b426da84609b29e1c24d06454ec632693ad8bfa1aea136c2b104d91e5e3cb938ba73a128a92ec9dd06b2515222ac5b508a909b6482826d0fd6497288ed11d0aaa480a62ec36b076d1fae326866f0aee2de45c78ad90bde149c4ee93a10b52170c2ec85dd0d76163c5b48a6900fe09243f583b916ea034c1cd80bd247e0f8462e9377a4b21f623f5c50b170219ec23783e309fe1faa92ed38b15b22e545bc8b8f120a09b43238527274216bc2e185dd16d229a492e83e307c22e045ba93770aee19bc313869b09f605a4941834916b94dde124882310524ba42f7852726ee02ec9c8539b8d8e1b329c5c90504da4dfe2d493a0a6fb0d648f653798c7a50529bbc67927914d8e1679376a6c300c49f9532d8cee4f5298cc25526314bee33e93ac8fdb0f843f652ef8cf64bba935c04b288d498e00d93cea46319dc99645958d0648c22c9c5950b25494e33b9262a49b19e4929523f8c8e4de2917c051245d48ee342923a904719e4a1448178d06505a408c68527e9203e33e926a901b01149e9480b8a4e4f92404c04f27bd200e11f93c28ffb19f49d847fb8cf64e2a3f9c67724991fa62f492fa8fcf19e491f47d781de0ae2190c67d064114ee292853a8ab7149c2ad41e5806a07920f0c03503c1078e01a81e283bf00d40ef437f806e0dfa1bdc03706f50df601b837c815f00c405740ab806202aa056c031015902c601880b0826b011409a4133808a04ca098c0450261046e019811a817f010c05f40c38086030a060c0430181031602180c4840f011c1034209808e0822102c0470409047e019811e870300dc1c041e7806a079a08ec033023904660198118873f01241cf43a180920e821cec04907390e9602483a4874701241d14733902e1cca3e6c8170f991b8641186e08f8f208c3eb471590461c52009c7f300251dee3f9877a8e471fcc39146eb8fe61baa3c3c7f30fcd1bd63f986f48f0b1fcc3c346cb90161b2a3bcc80b0ef11cae405872a8e0f202c38346fb90161bea3b9c80b0f091d563b987548e971dcc3a547398ee61ce238dc7730e351e863e387a08f231f1c3c847198f8e1c623e7c7fd26c51eee3fe87fa8e8f20343a3477f901a1f3a3b3c7670efd1eb63b387ac8f171d9c3c547778f761fa23a0c7bb0e811cb63dd872c8e4b1eec39246c990221b22393c8110eed1c3e408870e8d8f203c36346e3901e1c9a311c8090c451b86401862280d31b8c03446db8dc201a236cc6db00d11b3636c806880271b3400946cf8d9e004a365c6cb00251b263648012a67f20b435047b182d60c7c31086790642169430d859f0d42209440b87b109d9492633c9248863b19f418e431f8cfa0c7a191c67d06451a4e33b86928d2319dc34844e98cf613a2276c67b09d9139633d84e489cf19ec273453d8a4a14f229fc5250a7d15062928540a66b012ca195329809a4f42973c04b26fd4b963409360a5c308c497252dd809e4b9a969c52d26514b2602892e0a58f013499f529d8be24c4293ec68525b9495e02892c8a3df08c4969519b81464b1a410c0ed2539084602782108427013c1094215809e085210cc04f04310ede02883b6877701441dd43b580a20ed21d9c05107650ee602883b88d7f1a0435f46bd8d021af235dc6810d751b0634086c0842f013c10b41f1807a07c23f8c04f24ad13e634184f889ef1a0c27b43438d0a0d0a27ec68309f913d634184f489f71a0c27d47ef8d064e6a34dc67f0d35074e29981d286e714c41b940d18096034206ac04b01a915d629785748273013409c413d809a04f209dc04d0275034e02580d2819b012c06640cf8096033a05cc039017104de02681368a9b14b42a6454f8a5a153a2b9c52f0ae515c629785708adf14bc2b7456d8a5e15b20f7c03d03dd07de01e81f683e700f40f941f5807a07d21c9c03f07250cee342833a867b1a1419e433f8d0a0cfa1a0c68506811f7633b927c8aa314b42a846998cfe1a623cec04b286d1cfe33b942e8d1700f4a0246038d064df22d3c04f0fe109b65c9860304da16b42d48ad916f22e3c4ee864d289a1aec2af83b916ea514405e839b00fe4584751858f01ca151470f8a6904c243c22afc50b170214042aeca69080706ec9a3426d971e2de433b8ad9172a50a41368403287e5122201c8290ffa1f7439f85af0b52191c2f785270abe0e541cd8b7508ae02ec13e824914d109b6a248b8f0c8e2b642f78677172a50a441487fd0fba149c2ae91ef0b5e16a49bc8b7527921fbc410882310261f2c2e1826d0b4e100c03f92cd16d2141434844038cee240c04480cd0b1a02545c486390a761a2c1ba8403084a2da2301cb8f16f2191c56c85ef0a4e2e4ca22944f172a180c9998829104e20ac3fe880d0f8e1f743ce8719266a15dc33a84d128a6157c251846d08de2e048cd917b089a45828cdcad913ba09bc8cd5453971e2de4a2793350aaa515c03f9452a8af04eca27860313ba515c1ac8fbb03520704848545786b247b42288e9ea66b512499a89dca8a7085ca29544f96f22e3c2fe83b916ea0e6c90486b923b551165c78b93289e5114a2489dd16f24cd656c8b950a4e191c99988290ffa1f742ae85ef23de07e4481826d266a2e242c6808906b2509407394558376424299ad33310521ff43f7882110461f2c29386770b9a18e429d93350b4e0dd420183df0846) (q (ReplayFast.packedGroup 6 0x139a969c56d0ae616a42fd92d3295a08429e4c47909210ea6136864f16ea50745ca83a90d0614bc28b847f0c6e515ca5a8b9328b6135c9e454b59712173431c924929674bf434654578c9e161433684af0ada15cc2d485fb25a6515a9e4d3c9284552c60e581eea95f177c2e054ad838e1532a55c2bf2945529e1b583b2a8f71414a24942fa85e2072a0ec3a90a1209b49d286530a5e50745c4947b1726173431c8817294e2da423094a98a0a4862a53c2bb24f205a419a94a316b94dd609582c926ea125aa51c68d271a0c7aa3dd41516d2173c40b869b057629a41938b5d04960c74944834b28f550763298585283a528c33654a583261262a51c5f70ca60f3c1ee856ca83b17dc32985850cde15b42b7823507660dc41b592a50a9e0b94a0e549988ee1242a49c257018e0a621d4c26d0a2a144432985f72926020404283a90ada0f6ca4c89dca9272dd428a94930a21528623b8636a93b08dc108549384da194c3408b8107ce14bca49949d172619b4338858508ee4f265c783af2791527613689dd0a02527425b85010ca61a04297866d0ce218dc2bb85890b0a2e242e686390d26206c40993e7269e14ec9c4837516ba1254163949f82be0c5aa4ec26d0bee194c340852f0ada16145c485cd0c721a4c409934f09ca11b45c79422a92709b42fb8653095e15b43359422a8af073c10853c9a82a0e4c2484b8f8c6e132c086855c89b31de41c043a7a63e1392136d49304da0fe4a2b87ee84db2e04a49945704da2e3c9d883a7172a2de48119332874f021432884d9074e4f22a49cb8f16ea515c136949316f20e6c90483cd2439526e1bd94978ece01a2a2bd49b2926515c5c9826d010a02044ee94970a161a6c0e081bb21220d241aa5497810a04ec5bc80870102240c4ee85130c9a1374a4b549ba8ae2e4c136808501022774a0a8461293307040dd90aca8af09b40428b8f29262de409d84dd29322e542899333104a1b44a2b847907161242a4cc4dd010e0214040890313ba1934a4bd381255a07040dd9495a166428c24e8f6ca92709b4a2dc9030ca213640438085010211dc9c092ad07ae516a1c6c5db071a152aa46c5d90a95517e04e80cca8b71254265935f820604da94ac10b0abb056409b426d8aba2e3c1368b7926be4ec45ca933328be408e412931f28b651145c9941516d109b64ee855d04da2e3c811929517295146230921ca04719444ee93b128a22dd456c9023017a01f40698eb6a903090c2c7455d84da0c245c789dd0aba2e54999943f905a1b54a065295a66620b436a830928191576a468b79171e27742ae8b810a162dd41dc839b287d1576326948d16f209b427085110aba2e4c94a8083062a524ca0d5295a91a2de427085110aba2e4ca4092948abb2774280944d0aba2b62a46c9dd0a1a14245c0948d172650545b484ff08c24862a49d4590b1d52461a28340a91b14245c085010a1a2dd41f381bb291a4e245ae9411291f2b649a38a68a91b1edc40e9452a91748b4a44c23f062d1f7e1f3846f0fb21f7c98f93990f4213b421a81ab0951521e9ce87b2a90b095419d5483857e0c7a94ac26d0c9a19b4121858f252a0d2c18b5481a82a2da426889dd0a162e04a2284ff269e1ef49f2547f8b1e19b2a3eca6928f72c5c0ee9378a8e3027406a51e79f7612748f344db8e4e0dea136c26d09b651c49af8083171e4ec45ca9333104a1b4426f86750b1e51645c9945b28f62e02a38c4db04da020ca388b950a2651f45c993a10bb2163c26f8674a8fb2e3c99988250da251ee04184df0cea163ca3a9456a8f31414a3bc5d30d2151d623c947387221242a38c26d0c9a4ef2a37c6c90de1136e136865109b619c2a36c5db26a951ae04e92e6a8d3027406754678bfe519632686baa8c7134433a546187e613d2a2cc5d9274109b61368b8f28b24ec45ca9333104a4c7ca118b7928c22e4ca0a8b69288a517aa30d45b28bf2e04a2ec3f90fdd516e2809228a8b3508c9af54518bfe4b929afcb75171e2de41dc935ea88b11bc9fac4ff27e909b6a11944504da2e3ca288b9328b2142c1fc8b9526662094939869b14d211e427d816902fa0d2c5ae8b1704960afc191545996f227745c0851308de50443268b5d0ce205ac26881bb282a2da427f84e7250a1472a28cb7913ba2e3ca268b950a264ccc41286d128a2515e5b4850528a71fcc5345451a4f205a45c79333104a513e939817d16ba1ff4534544d8a1650445c08b5d08de14040b584e725324bb492954498a0a511e2e98692a79f176c9e75445a8462e3c5ba8b7907360ee44ee943f8376428c9d49200a86f176c1f99354a8674bb434754298ba6140ca02937da5da1a4a92ec0eb01a51fae2fe92e48d33069c28f435b8bba1a62136c26d13ba50a41ad93b126f90d6e136835b1726508c3f593a10bba11ac07a925ca85f1b4c28d435b93ba09b4a14843d088a10e456c8b8f284604ec5bc942f172a144c411882b0da611e427d817d06b63eec74f91db03521274290542f95b2157c4ee542995b211a45ba80f501d602f40dd8e60a82f1184a0ac5dd27415016237850327eb0f8c27253f38bba109a811cad913ba1aec2fe8b75017a3adc06980d501ce008c04e90bb026e408c0d28fd8a7cb06ec28e53df847207da9eac2410b1d4f4e1f384e4a7a3042c09b53cf8722152a9e4c4c7098a) (ReplayFast.packedGroup 6 0x11942a9856701e203dc8218dcf20a607141379578ab1f03fc08c557984c2081cabc81e0ab1b0184033826f011a081c057c0af2b171b9c3945589878242141de9087078a420c1b5908d087a12fc1d95587877a137c84483c1210a421c03e84692b0b10f484655839db20b5cabd5581901a55fe382957d8df20462abdc06500ce078cabb811eaaf31b8c38e55778e4a1bfaabac2ff038a0822ab2c08d2ac955ce37386f0aae33b640328061080210746e7808d023254ac056556f823654dc099556d801a078aab5c08d0185559606095650de155a633290908e0f04040b981330e0e1c42ab3c4af2119559637380acaac71c343725561812a039406746a3a49e4a24351555f8cfa185c3e7876110521a8a30bc6170c3e5576350955ba4ea0c72aacc23903e5555e09582f705f608ec0f85555857a0c2c16d55538352050caa381010de61c1c099536b807e4daaaa8c0950171553e23f84c8aa9b4f8c29d461b8c360c72aa5c1010261552606e80db20ad551e04880c09ddb00cc01b80351dd9551639286da9017190499987db101531761e58c5caa8703a41575541a69a54fe91a851eaa7b055c09d4e8f81ce3a3aa9dc0e701a554e608d95378df21c12a9ac5f90b8154ce0d58e56aa63095493e552f84524b8aa96c34f04aa4cac3148342aa571bac37e552984aa0d0a3d4d2e30f51549e097864b2a351ea63d484d4aa4b190c923552382d64eaaa90c10b0271547e30c951d8b3a1392a8dc30b057a0c12a8cc24929c1545e0b59252aa2b06ec3ae551386a21af2a88c5f90cae0ec42b6550f83ba18f429e550d8b4a0c8aa85c5f32699542606f80b0aa0f077416d54eb8ba653aaa82c5cd0baa2abaa81c5ff069e1b02a61c345058e530ca74527d868a49f2a74c34529d154061978636a9ff42441958fe4a9fb0f8c9c454fb84064deaa7cc69329ef4bf4923448189020d022d0c5a109c953d632686bea9e7175434954f18c9e15d2a77c5d326f953b60aa8136a9d7175454554e9858e0cf2a73c12b0929539612d833ea9c718ec34754e1817a17d413c54df85824deaa6ec2032229536e05e85f5284d53660979366a9af04bc3259366a97f0b0418f53aba5320c7a9c1c15b0275188e3a58622a0270fbc28849dd846a085a0c0c18102fe0cdc9c1426d84da4eac4ee901308f21fbc27b85af07f20fcc93f818908c252f60dd90a8a0272774a5e8b8104da4eac0dd94d709fe2da42ee94bf24fe0d241aa901303124232a6bd4bd04da4eac8f4835506924742a5ed4bd04d953560be8354a9a704ac24954d18da21c5aa47c5a509d9514e23b8492a40b12749024d8f870a1242136cb93275609b423c84f507f20fcc2308b691b1b141490a426d84da1b149d58b93170214044ee8d8d1b1e19340dd90b523d253445bc846f0a02514c0dd850110264d3c273816b16ba0d3ca4754d188ee135c24984c902ba041c09b54cf80fa11aaa66c2c705ed531e7e781a91d5951760ab8136a8af1be436c536982fa4da2a27c17d24bd4eaea638b9528ba2774a2b8b9308f206ec9d58b790a2e190c1fc924709f620940b4944ea757517423c85070ca2135c5ba8491092649240938123105a04dc36a84cb06c64eac1e583b5061219cc2c283930bba49e40c6927ea99718042e054c986560d52a63d457172652f6361826ca8af517413689dd0d0e515c36254b7858e18daa2bc683120a240c35594570a0a2da423c9279297a05f40bd817716ba4c4c31b82bb24f205a4a5b94a2a8af06eca2b54c5830a063483d54c3868209541ac545d97022774a2e85130a2a530c28084ff17262da42ee94bf08ee49fc1a483550376135c2498193031a3f7aa61cb8129862da44ee847707c62e5432884d7298a2e4c33f81bb298e05ac5ae834924fe124c2d585d9025618dc5c48a69162e0b340ee81f521c9531e27487b90f6e1c6c41581ad266604b419283b10995531626b865108ee2e5498385d326660c941d885f90ada132c1d48577171218e4a24881b27ce14ec1ba849526bf049c9af54c384da530c5c985dd24fe11dc4ee84d7092606ec1a4819306aa422aa61c6870d8953062e686390d2552fe2ee816b0d3a2d72a2ec26d28ba1b0c5c954bd8baa29a2a5dc2592973096c15a54b78c7618e458b8b89279e0e44a5ac66502561262a2ec9dd03762e04280945794d21fcca28c81d0da6147a811c16301110ea6327945684db0ea4136945d04da0ea4a2885cf87e61fba136cb8104da0ea4a5a9261172a173c5bc86432046491aa5ad261172a2dd4a2894151726140499285cd171252b62c293cea89b1fbc2d78696a4c3194c2fb86ba971f1754346455fa4c213942cb859d0d264bf435043a98752157c2858b950a0e2de4321847907f209b4297864f102e2e3c5c9869b09f629a4197816916ba092c1908cc1a4ea491a5c7c55f0752142c5ca847907f213ec0b4817d24e22d7256cc5850cdd157e13683a913ba2e042af85cf0a250a3614685c08b9f11dc1368657076227745c784d728461a142658b5d02b205ac09b810b1981157e2868b790abe2e4ca0a8b69288a4d3c2e7455f8a1a2de4a26855f15b151f692784e50b3a1a825c7c64f0a5e0ec423b942309ae2e3a2e7c65328b22e242e7869b06960d2458b82bf16b9173ea0a8b690b9e1a6c1a5947ca8b715dc1ca856ca8af1614969541d8f6e)))) (q (q (ReplayFast.packedGroup 6 0x3c423455918af611aaac6d57b0231562e120866eaad355a490e558787a20ee2ac2c6270925560e2d485b5084d55a69d89568aaf71d9c3805579829a563aab4d46508c203d423483d32ad24752ab8c5b50b5210a2ab4c5b50b5206542145567a5121da41b153c1810e01fc23452cf87b64f02718c0f12ace4b3c0468e30aacf03ac75b52cf81e2100405f86f10dce02c4718508982164ca2842c3c30db9420e07b8469205f021c15b4e57a4864d0c6e7c5c719a318ec3464ccf8f761dba2bdc417083e17022b1c227006a01140a292e2895b017402f84378eb20c42057c64f0c6d016e244863680af015c829805b01ee421a02dc05720a6561c1de805b21060f1c1df908f210a421c12092ad007202bc234843f088210dc21485b1259a159c14e82b2815f421c1de846a80b7421c01f805720a602bc8449587077a016c1208089009a012c7ae8e57091e3b6407e957108d5016e96784ad0802015c82983bd007e561c0288089047240bc1199043038a08fc832805b1b9e423c057908900ca0184033848f1db20b5cabd811f0af61bdc37e86e30dd6081c056826b0116023472b844101a112b602b9053077a00fcac38051011208e481782332086071411f906506d602bc8448393091e14d4ac143778dc6081a175c0e52aa1015e02b8dcf00b602bcab4908880b70ef484792cf078e421c84180f1083a564202bc05b00ae40bc01e829f2b0e0ef4175801d06ee08f4044959d003a0ef401e9587047a022407d802b015202ec07c84ad210a0efc84185472ae20e4a256c47d077a333c66884ad0ac5524e08886368ac708f4014802b076e158c2c28637059607ca1bbc3bd211e4b3c1e39087210612b4ac294a685d7016c02b902f053e0ef417592cf210e0ddc03f82312926395c2208468a927410c84783c721064b3c02d8ed92b0e019403083bd011a12b413794a7085a030c37981390df63d742a4c0fd02310dde967908f078e420c1b5908700a200f4ac383bd199e33440448377072615242568c5d294e17e421b85c10392193c017856f29260842256c0af2ace42221bbc0eb1cae3b640579089077a117cab894a701fa12d47ae42eb80ae40bc11e80af2112333c66882eb210a0efc84184890a8e197c31b81cb2b1607ca175c0af2112197c02b902f015e42241de8ccf19a20ddcabc908305d612b4ac68636895b014431a84ad0b0a50ea175c057205e08f4ac3803d255a421c0758e5705d607c2ac6c057205e562e1749074aaf308f40579089199e334424485470c6e072c0f8437780ae40bc11e80af2112333c6688377210612242a3863706ff072c0f9437780ae40bc11e9587007a4ab484380eb1cae07bc175c08d00ae40bc057908900c2019c1de8ccf19a200b40e181c70396410c31b826f095a422c1db84090aa602b4ac5820680b7015c817803d015e4224ac38061077a333c66883771fbe023c247848b2106422c1e383bf0812423c84280ad047a014437480890ef2016c2b1863703960bac0f74377831a41d202dd5a30a6a0dfc1b384d7076d015ead29083077e4214acd82612b1a55e476c95a1046e410c0e280af2112561c030805b00ae019c845840901621ba439081e106ee41d4091818d1fbe023c36581012b2d5696abc8ed9015e123c84455a1807602bc8449587255a42141df848f21051bb6032806100ce077c39286ff0dda566608d800b015555e6acd958d04c2561cad085612b3242141df908326d601340258f5d1cae03f404695788ac30194030800d00221582accd58d2b36561c02882612b424dac84180af21120194ad286fd2b31569603080670dd61c8c058837903c156860328067046e090c8219065038a0b5c08f957703bd566e13080af211201940308067077a423c96783c721060dac2478ed92b361ba405580b100160034200811907261bf429a872303c1566e0579089078e420c2478ed92b0e019437d811901f603f4acbcf5d2b2b12d409c558d84c2563484792cf078e421c84180eb1cae02341b580af21120ef424795792b2e3b6407e85351eba0e4c25a845f294d563684380eb1cae023413080612b2a01fcacd9083210e03ac72b95a100220efc842826100ce0ef40f0853506f2568c2a985672b1a410aad1c07f0b1d568604683bf210a0984057908900c2019c1de80ab0dd21b9439086ef2b4207840e181c52086159c109826b2ad610b426b83b8ab430efc842805b00ae0ef429a83770d8e0714821959f8ace163aacdd59b011a567672b80eb210d566e13080af21120194030848f1db202ac37486fb2b33047c16b866b20c9565e03080672af200440f095958e42564e37480aaaaf302bc844806500c2123c76c8561815654ac08c40af8782421c84280af01d6395c2b095852af1158684380af01e2373c0758e5701ee414c03f83c521060f04842836b0792423c1de8ccf19a2100420a841b08be0ed42a985610ace170482195932b1a070c0e2902f0a8e07c2ac9c261205e151cac4c1c903e102beac48f5d078a420c1e0908506d6014484383c9211e561c1de8ccf19a24dac11b823d04860904821902f20ca414c0e282ff2b22100420e84150836373c13080af1cae11041da85610b82027c06740af80c2019c137808d015e0812ac8d58508c955e61e4908f078a420c1e0908506d60ef41c98547205e14d48438067076a) (ReplayFast.packedGroup 6 0x5b9c6898d150076122c2478123025618dc89a8037078e04e47c180452dde1b64971870f0e3e5b843848ded031603c47f8810102620c2c91e804f039e02241688231063243140b885392ad95bbe06f80db2ddb37b4b348e6eadcf04fcb7356eb887a44dab74c66b0cca436ab70c6e70e4e5b82b73c14902863bfc7c196e5820604e2b71c47909ed5b86204837b001e02b2842c04921095b7e00b801d01115b760e582d0adb7005400d8088adb30b9431b56d7881202b2b6ac07d00fe0b8c18b56d3ab665a7ab68c3d901ea118ab67c36d07255b361ec843d095e0ecab65c6510c9e0edab64c0492d8f0da4a4d56c580ce09842b081e10e421c8c37486fd0156002c08c56c385ca07cab60c36b18ba0eccb5fc5f90add563e0a4958e8137026404d85c0ad7b12ccb5956bb8a8e0e4ab5cc2312c855ade0d595468dbf00cc36f56b586d215541cf56b382b65482b58c477099d5abe01c80ed0111554620f9550ad5b10ec22385c0ad570f6423556a98e4e1e0ab53c5fd0d815a9628695028d47092c35147eb8a1a1faa9dac64506164ed4350428985020a242e056a3893a04cab50c0ff05ae046ab4fc15b096604e236dc0470786155436d872d04115a7601a8147008a0f24a97569b87720eec040802701a15a6610e81c503c55a5e2279468ad2b11dc26b8494ad270f2c22794a6a52303dc9485691806e0f14971568f812202fa696cd1306ba34b2b46c09d26255a2e24e80db2aa55a2606d8c5ea7ef050467bc0fd026133963dd87b483bf33949fb8cf6802300440ef56878dfa0462b42c0e5012a0332b41c08f0155556629685332ab15a0606e8c5e99cb08a41118ce4aa8b55140f353bb838a4eeab3ed67d0db159fe06f8c3cab331b7436c86e90df25662b3ec6f9023d59561789654acf702540684d21acf6348410f8d0aacf708b41118cfaaccb0f3cb3256798f9e1d8419156558a5a14ccb2a5677a5121d0a669c53919a559d60a18132ace701240228ca0ace31894318852f0a62132c264843d076959be2978533042959b66bf85191af959ae2968533047a07cab34c4452ac1599e23784e6accb14bc29884af076d598e1e98392aca300ecb28566199ee322c16b8d3aacbf01a43b38380acbb0f4c078841d08d5596e4129273063d5966296852f00e601c42c74d379a760d746904cdb99b634dc1ae8d1aacaf03c42315655847607ca6c3cd771b0e1274654565384860c5ab28c105012e4c4ab27c52d0a5e593604280830b1d592e3dc9395063d59261ed964781ee11a2adbc17b02ee00baa31d3c727e20d9225dc0450976392a637c5a90b620a6225dcc6f18d601240238ea31cda12ec2b3856b0cda19bc25a95b6a56b073c16844bb808e39b40248ea318de31aca3182150052073c25d92b5027156560ad9594a8c7012475180870106518c75784b5076e00ac09c5463808e39b411a823728c5130e23b847d027112ee25d84c30c6d4ad604280832569591611a8214ac87071c0f74ac98c7618e45645641859a096419d563f8aea52742b6563d8aa208f42a5563b81da109ab1cc0e728bd4c6e31a931a8b2b16fc12c825b0b2958de23784ecac6b04bc7e95633847607dab18c52f0cae528237ac6f50e2558be321846f0abd58b6a5986a0ac570774311455f8a02157a91fc527247d58a60ab8138ac4f18d4278923306854bb634992ed27a51b8615e864b0dc11a661f385e70b8e1404349881b102620743cc934f0da610cc34c84e8ac4b0ec4a889613099e15d4994823700520842b11c5090d8158863619414ac3f04bc7b4561d82b204eab0dc7c71025586640d96178f761812b0ac07d026d4c6e27e83ff2635584e1d88657098958461f08430ac1f4bf492452bf8a5e4afab06d24f26654cfe9ca933eac1715e42f19314ac1304bc7d356078d42167c18e5605854e098ab01c6570ad94c562e593148c47555415e8622ac0308f40fb55ff8c4e11ec33695fd87ae0e4aafdc24b2ab957e62c28672abef0e6c94e88292beb1e6421855f38a024f4c3db881d0d2157c62858460abdf185430786130e9e4e7418284a70612134433855eda7e20d82af5c2a706c157a62f285c90c09579e125831cabcb071c10854b98c6a56b4a5c8340abc70fcc1fe8392abc30dd421455df825e3db2aeec3910bb615441798496abb70bcc24c55d98a8e1252aebc7cd0fed57561ed8468aba70594ae8c0f50381573e92786a0ab9b1ce440041218596048417b55cb8bb6108c214854b01e216342c58088ab9311e4a6955c78af214ea985d30b0d4157160be9278ab87141428d55c18722125aadfc47f24bd56f6230846b01d61172addc10d021e56e632f8636aa6b06acab252d1876e0ecc9689534ab6f056433195b5827256ce087810d0c6d56c6014945cab3b567436655af81fa046a215d4f10b1d109621585af084956b61668259068156ae1df8369023255ec1bd55a98aaa081aad3c0250171569606f80310292047c37e86eb25c6568600180ac8e5f155410383a30f161cbaacec6e3040a09ac066559b8a86106c1c9556981be00c402280fd0dbd4b3e2d885bf084d116e0b180e726d5115622a845a9f8701240228fc29c6317dc360471d9c621934967921c86ef0ddc38e4e31aad242ec0df81bb2762519c90e846908c2420c8bd82a5054e38c2913c0f708d5447688e9226ab2f)) (q (ReplayFast.packedGroup 6 0x5b9e9f38540adb31714ae35631a60a48d691a8520aaa7039ca34513788fe142427a4d158fce1d7438c882a99ef1ef4927929c86f3077486241fd81fa33da087c1410a9100a66898d1503fa3e0c01496e7227500a601483c106f244da014d55303fa3e0c0818eff0052020c03f810f01f658c489b8049227e1b7cb769708ac6300ac0fe96311f055b2e37396fe86f307f47c1810d0052021c0158d131a2a0de48a083c9078e44ec89a96cb00b50de601581fd1f0644e4030955302063bfc0858ff1005201fc07d8023046e08f41219101218a448c16b96d92276046c37e86eb0e465a641bc96ff078a37b4add9134adb307f4b6c55bb883a02e2aa9c1fd1f06040c77f8d131a2a05340a5913b2b76448a397c0cf019a10b4135872e8acb1bccb4741fdaaa6126c2b281fca9270eccb5f83b68227044ca494565aaa6126c01480870056127489b8565227d55fe046957ea4d3176c9345553aaa6414401496e9810601fc0e0557f81b202b2aa9d1392aa63fc40828eff028603ecb74957f2ce9554eaa98e6f22725c04014807f2e055c1e0e28204ae07008c067555381b6554c21680fb034a59d438287270dce00a4043802b227e5c0c89b83b3095e44ec28c913cae07024403f80872272118c20080ad1bda107489a969186d20efc1bd5419803a005c0b083d9011100a609180288ad70f3c0444029821e03ec00e80171dfe15ac8a09691005244ec1e494192e0e5c340ab913901ea02241e69703226d5c3689c94190216066477f97070ad64504014913b07925a4408780fb004603c436f8049008644dcb858e6eaddb036c06f96ed22715c1e06b9419003a005cb83808902ae414406d80df227239bc6f69669227d5c1e89c808500465c1c6f680d7227e59a473780db2e130704828570781ae036473780cf2e03111489f56f388820ecab18d13f097e58c2a0cc56b228200a489d96911dfe03ec0158f832832126c24e913f226e58c62b283cd227157662279560a8330f24abe478b8f1601a2145c28b0b8115961d9843d227100a689c8029226e00acb794029ad2215ac8a08eff021e03ec02483c322720f640148f8302b65764b6f40299dfe58c4828913907b25a4407d801d002e00a4b74941901ae1594044813102ce1c1489186f902360b4c16b81ef21895066b18905122725ba477f856b22820f0c02496910066043ca0c56e980465c0489f8e6f088a03ac06756e7aada450aa0cc6cd0e0603ec0988049021e15ac8a083c32d223bfc01992e30dfa03ec08d82d3061650648915631ac6244e2b48ceff028205340a58f8322765a44891563187b258c2b48cd131a2a56ee33195b28f5b198c02d456b9dfe00742b587ad02920534828970922751eb62b5801d0f5a44ecb8496e88f5b1eb489a856b2cba44e23d6ceff01f6046438087ad0dfa5b9c08783c52d22135406b8d131a2a450c89f91390cb256cc9588f83093a44da2b5ceff1a2634542b58141029a56ec7c1456b9bda3bfc07d801d002e04642b580d700c2037c06c9051227239bc1ed9631011244ec0ab97072e1a44dab83cf830e021eb4b83570d80465c2e22080ce8ad7008c00e801700525c2c268856aae173bfcb7380fb021e1b7c1de913b227258c40d1437988020ef429a8379072644d2b84c3dd0e1d56eeadd913aadcf00a4b73570380921b7ab73c049008e44dcb819100adb33e0c6898d152b7558c60b280f52dbd576606b86de8ad70ad42494565825a007400b802901ae02240b38165247a414410880db2dcd043e0879123045e45041109101043600a46898d150ad61594083470f82ca5aba2b5c10f0ad60b2c17b456b8052043c8918227218a0884880821b03e608540879123045e16148a0410fabb2450411490c50052086c0f7821b005257648a082232202085411490c5003a005c01182b500c603ec6898d1505a60b2c09296d92c624a9477f856b023644dc37b810f03fb1c3c89d410f821e3e0c033806303fa10b428b913eabb3007400b802900460ad410d8d131a2a048c77f9709226e5c0c880821d218a576433096d8abb319acaec81f2ae13043c7c1866b22761274335913b00ce018c07d957d89aa55f43d25707893a13522b2c56504295c161d096a906f95c0e2b38214821f086cb81912302b2043c18b5703843600a46898d15044208bc88091412e120852087d703021e344c68a970722020874b8290c4ae0f5c1c8a097031a263454b84c5652b655b9eb738e6eae0f5c0c0878d131a2a08a411790c522465c1632796d8ae07086c01497052282088cb8157059a263454ad98103021a198417b41fd84361c0c3c080fb0052127409a83a30aa607f4b81c21522015c060d481a71f06042c7f856ff811e02b2b7ec6550a1a5a9ab7dc47909f55be60b296f781ce0702387c70f2dee03d489c56f78e1e5bd60b281c099ef0504abf8cf6ade75b3489f56f1811a036406056e7852244ca387d0510e1e44fcb738eff02465a7c7c181a91cde44e41ec96ef888a5bae0758468adcf4144387913f022e068c0ce96bd1f0606a47379561088a44e2ab6c65b2b651c3e387913ea9ab059c95c470fa2861c3c093819d22661acca6a85128e1f414489e96e72272450c33486650cb6448c8a0822f0e1e3bfc0ce80332d7a3e0c02280fd02321be489986b32dde1b6428b83c32dd51c3e891822f07b2) (q (ReplayFast.packedGroup 6 0x5b92c1fd0531f0a06a4738583d868618a4360551985425462998c203266160eeba99778b073172c98144878c06121c27d4d3d82fa5d522d1c75f104e581a2cdc5a30b35338e6718d3cb06f1754b16583584660ababecc52707ce5f629acc6810bfe4d62c19c3f3226d40be040902eb063142c9d6582f82fa48ca972c50925c95f9619885c0890f121424397e50b8160b61638345304d60ae74d8fb50352422abf3c0fd02825f9ab1fd7ad2c7d60a60d9819aabc302a4af05827869e5212c12c5f70ad9608e15297aeb0431eec3e1581f8bb21542c0ec2a50bd21822c0dc03f007a1542c0cc65509894cee15285e92675605e243925eb02b0fcc213581382fa0954a4858118f1e1032c07c68f251f1d2c40f4af7951e0a8457b45938cee0b043258593251e1a32c06d2890c3d4c7698e980b8b7218da98ec2c926396026b9386368c3f168c30f831cb00f1b1c37258058aee0c243395491858e5242c01c60108b160061249604afff15dc1ba854aabd70c2caf557fd8c92156abfdc6290ce55fe62ed854cafef0c2c1b057f5a71a2e3abf9c5f50f9d5fc618582dc96e7179c5b957ef809e01442ba4213810e084abf6c9a7054226da566cacd05422952bf5caa705422bf2bf4c2c72a5157ae5c793432bd55f9ea9c8130af9f149cbe753a7a74e520aa04c02b005a5022bf2c25704a600ba946c67d05824f1c325928cafc75c4c3fa47a189461e843b157e1a72648fabefc5d10a755f760098708afb711fc31b57d98bda1cf21c3c02d070e5e5abebc60107f21702beac5dd2ecd5f4e1ae907eafa303bcbd255edabda5d7a973c35525cd5f3e3238806af9b17dc329856e8fbf0e6c3ef923eaf971b543ea57c9854e0d92be3d567297d5f16129820f03a55f0e0158182af83044c0c157bf944e5d7615289b89f4341bcbae8fa0af7b179c30457bb869e5ee612a833e89f313dc27c86350b7e0d02bdbc62709f95ed620c84210b8154a61a79528af6716a42da8422af635c3c1a057af8bd2181a7d5c5851d23193c2b74b099d2241ec0d48faa8e8b1d143b54a439612290c55e57ad80a20ebc01757ab846a084abd4d1ef052a0a74b05c2392f31575e2e285792c16575ca8747c78f8e1fd2bd3c29505261804a3457a584820ae2584c2a705422c22bd1c5fb041e074cb00856e814b029404b8426af4303dc15c535da6ba16fc27c4a43854a290a973c29525ce0a72bcfd2db2652133abcec5cb04cd5e6e2f6839b0fbe4cc2bccc0e905714c6e2ca931b06855e5e2a8963d03dd5e569c99330874f4c4423783a710495e4e98a873d0fe95e469748750af1f056409c578d8aee181abc5c645249e4a24350859f25e55e262cf86a08a7b173431c853ca63b18d4165931d09f95b862f496e0af0f5e14adb84f709f2121c1ff802eaf0b12141fe84f4acf319f4b3c57838b8a5dec3ad975eaf03179415393b4aeff0a84124942caefb0934a09938d25e55dee0ee824b2c095de6346881325121914979859f2c595d5e409859f2ead5dde0b5934d248e167c2ce861925f55dd61e883b2a6e70a949b957738be60a94bb8d26f26995dbea168739103d5db6668938d101d5d7e15f95e6ab2303c4ac844818d0a12020c0c68503014d8e31a9362a4b719e492d573d8b7a5d7aa59c5c7296555f60a6957cad930efcb6446db84461b6a057c52f015d57fe24495fea8770144a1d47ed8b921fb2977c3e325dd4cfe322933eae670f24b9e571981b25ccab8bc5c72e315b862e39716abef037cb70553581b254d2ab4c1432ad1185e2f895f68b37166c30b57618bee5d82b9ac14b2e695cbe1e9972ea77f01349df56a182965a82b5ac3c72d695b061e596c0ad47051cb51576b82920462ab2c0d92ac9116e121845aab53088cad4576981de5d3a92ec44524b9566e1ed959aaecf0d2c93f555181ca5542b61c23b2d855aee1eb96baad4b1954b52523f8bda48faab5c0d92ad55d9611c81f0a9d7171ca7555058b8e5412406c141101920261198808aec708fc3eb55e58462579225dc043097559ee072967a9c63194c71854a78796529a970c1c725c14b261e592c8a3df00f48f7533fa67e4bcabb0c6532c7d496e293925b26655d7e08980a503055d661529758aebb06a4743575b854a502c6e7572785965c9aa59d4b325255d66af6880eaeaf4a2418e575587e613e2ba9c5910b3255729d9c23f27655d461c9802701715d3e11c82b8860720143a68302ae9b0f3421e83b8891b123431b574b820204d2ba4d5a703e15d1e32b8572ae8b01140a386dc83c3088c29c81c503c15d0e327856cae8303ac2229468ae7f180422b573d845e5cee0a986dcae7300dc3bc86dd00120deab9bc5610dd95cd616b811eae671024ab25731834e5a3ab62c06500c25b12b97c03f01e21074044802107255cb60b280f526d556ee07895baa5230904948572b814a028c2e0572981ea11aab93c2c9005d5c9607a81a2ae4700b40f84463888a03ac23157218ba60f8c281840ca77f055c9df54b78d0a52dab8fc2c905964cdab8ec17902ea4c4ab8dc3e108195c661538b8f261b4c343045717854a181ab8ac6270ce10a6e1e683b485270a6c2db829284f317a413c57138a4e178c39e57118bb249fab87c5b124fd5c36416934cae13209493994beae0713e427d847f0a2d5c063ae871b105a4a4ab76d3a50b1d) (ReplayFast.packedGroup 6 0x2f043e181dd2dcd18fe5738bb91232246ca2c83892c610c0653c863f13da06ec5738bb908f21a0c48c891b0b9e49e41f992372faa05dc0bd9771031a06245919313070a0e4424986372b6e2f04b4f81cb039e2d6c0ee8f530602409a933c91912362b9c5dc9267173649e40bb817b26261f4c31f89ed037611e434198cd2f8218dc3df937531a229e2933c9ed037649ea3e9d267173627b40dd87d3179649ee2e9850528921474a628ae724f62ee228ec81d0da627b40dd8ae7177211e424984d10a391f4e9338b9b15ce2ee423c87d317825c445e48493092e0e24c5b4bc994f22e6c4f681bb15ce2ee423c818d09f60fe45d18bc9054e63243b8c771100162de5738bb914f227b40dd84d131b62b9c5dc945908f2246448d84fb2c6356dc296865b0cca205c0e593008fa727b40dd8ae717721f4c59195c9314a13445e486c32c622f323e9d267173629e42eb89ed03762b9c5dc847903ba62dc248849709a21f4c2a098d7031a13ecc6dc3f91746636629098cb8f861eecc6558d788f249fc2d784fb030a062c83d84091b99623eb7187ef031a623ac5bd2670e9729e40ee8b9b0bae0dd42a087d50e9655545ad47d38fa61b4c4f681bb0a41499e4f681bb316e0e445e098d7319a2f2cbea8b2314f2174493385210da61f4ac66c91b15ce2ee493c891902ee05ec98985cf08f21a0cc668b232b924dd4255863731b22e3c53c58d9975e204c92786a50c9a2f32c66c391319a2f02c6bc39117822b9c5dc927908f21344ae484931646063491b8bcb319b1734a09881b27ce499c53c58b795ce2ee41f989ed037611e453c977117962e3c40e86d32f8362ec24857718bba48dc24b8197085152d63689448a8a3110c2e0527b903a1b4c40d878f08f213ec1ef927aa6fb174c27f86190c1e4df49fa4ae7a8a22f345738b9b09fe27b40dd851f0f7e1ef498f924f27ea1864923545195ce2e6c27f89ed296a1b0c5e581bb28a262da34cc63b0d3152d65e48ae7173629e427f89ed03760a9c28f87c30f7e1eec98f9893288a63329f2c4d70a21447eb9597c095cf27b40dd8ae70a022f2ca0a8a790d862f3488f8bc895cf5dc457389ed03762d6c3618bcb296a207440f86d30daa4f9492184d11646534c23b847d175e04f40978fd30d663ed2c69c0f305715dc64f681bb179a2d6ca9f87e6a453064c249511f8bca0a9cbb84ae7a4522b9c1aa91ea95cf27b40dd90b70802634c23b850d0caa2b9c2ff8b5b0d7a447c7ea84b302ae534c0e08b2300fe0c2c18b91a8a23f447c75981ab2042061c0c28e2d1e8a55fcc6ad52b021d447e07382912542447c17f91a895cf2e8c4f68ae7017a54ec75958d393da2ebcc698fd5025e2d6ac69c9ed037654f485b58d18da21f7459158cf813a060ac63c127093152d6a608bc1279e0e44c63863b296a2c8a933c3750722499c5e058cd975e1fac5d14eb79d6e06a47ec53ad8c9a1b0c9d658cb979263261539892b18f1a4c2e38bc8b18b1404a6058c38aee19cc1848360b183074416858bf84a65f5ac5ec6d10d2162ee2688520899311dc26b84c8aeb70c2cbad58b990361eecc0e58b78fe629e2c5ac4ff09d2119e23387e688a7144c22953bb8c9a1b0221ac7990869087610e93bab167023405f58b1827604dc32895b2b05f60bc91d54cd868a04aca6654cb84aa532ac57c46f27a5576e93483912bb562b61ba8117092d62ae24c847b072562a607e86deafeb5fd49e358a7a6025ae42b758a586961a6a1bbc21d06ed5f6633d97d8870f176c1c357d78d065f5aa87c5d12a1d116e025845aad87072cb61523b869205f4c47923aab3b011cace472f84461cbab3cc3e12cf110461f184ff0821609609182d0a56f194cc1246bf8d764adc35f56798bce59e2c51c5d9303562863ad831cb13f1eecc4c589d8f7e146ac4dd38d25d562662f38604b12f178c302589586ea15dca46556f81fa55bac49c5c92f7962463f7988f8b5e49fa9f1d3e30d2562361b58392aa1b49cc98f950cb117172430458898bca1812beec5c91519080610097dcafff14042828a84881f1814bff840eaa1b5434276588787aa578ac42c5d1168d620e1ea8496b10304bc54f5777942e04bc5fe47b18f6249d4bbb587fa72a20b43b187b708de1a842ce84ecb0fb17c454a4377838a0ddc0f1587b8be22cd2c1dc2c1307561e62f285f1140d61de05a83f5084d61d6ba9962c830313cc0c0587385820c8abdbc50b07f25edcc185871821a04f2c37c31d271a1a4aa59c5e52965605e09e92c7302d61b61b5973eaf5b5eb42ba58698b5261a2c35c5c70d2561a6ac1842907a611a20bfc2cf02fe0cf2c33c17d308e0cfac32c24b267d516e1f0860528b610c22d0c8191026201c9a785a0af2b56cc09e479faf2a1e7ac31c6570762584c84484ceb0c308dc10b53118bca4c423e8c7d105bd59de15f824b03ba0c8cb3b82deaabb17cc126955cb0bf4a243e5585dac4616d489b585ba4e65d7abf9c3e72fe5616635e86bf30af17f42885607a49e4a24b03585582f60ffc27e5365849617549b2585381ce033ac28c1cb0c6d613e89b85b525c9613632a8636aabf175caaf584b85d218da9c7c1c1271d187e939861f24b1612623f850909f9611e2df84fab08b05f4920555f8be20f84aaf58438bfe588ac20c50b2d4d5b96944975eac471954b11415582aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17e43de98e7124d1f36280806b09a215c628d83e700a201343df87bd263e493c9e987fb247211b448889270caa133a258c4d1085f1404349989c80d71344217890f15ce248c3e689130a0215c4486937d00d617f4c72892680d71344217890f15ce248c3e689130ae22434027801d003601ac00f930726aa204c9a794051222143425897ad1796249a9aac5d30a021a42349d31f0da24fd430994468ae3140448f85c726aa146c3e187bf0f764c7c36886930c2654742b8535587de14042d485fd0bf2110c49383012666209436894c126aa245a3e6cae7124610bc48784d10a0e0fe42858911124e190cc74891f0b8e4c142f28829104a1eec2b885a90bf2110c21183010722245c2bc87cc8ae3247c028804f0c0a15dc9e7857131c2245ac74c06d00a2012c039890d0a0a63942358456b1cf583418058e58bc2627e94386a095cf10bc487806d00a20084025807315ce6394489850707f2627c23c839308d6125c27d8457031a16a493f58e589a2135c488989f121a13fcc71c7af2889627e4888ae7122e247c2e28051009e505432d86c30cca249c2b985e526220c0441485792c2d3f860dd8fe095cf17649d0865b0cca4c04a46927f0a5a19fc00f807115ce016a217c42f085a1344c73892331c6184c30784d71222639428d87c10f7a4e7492784a3253a0e6cc4f58e58a0a639448658e7885e014402785d909ae24449d086650cb61b0c9e78573124e243418083e10c2d638e217842d09a251ec48698e331cb176c03680730a02244c1f9839108d2108ac71c4d1285e1a3ac4fc92731be0c02573c2e903dd10be216806d00e611a421747cd8b9a18e43e686d10a7653041ba850108460fcc489442f922e2b9c49185cd0cee1494028804f0096247c2f398e3124e627c180864f0ae615d42bb86650bf662647559201223622cc3fb842f04e24962c4fc5cd266615e4c4f8828b1c7247c5738923122e1734c6f83010af26264ba3c7f70da2504a573c91700e201cc573892731be0c04361891f0b1e15e490f4ae7922e638c573884500de01b4028804f0cca5d1c48f81c1060206ec2bc90aa95cf01440278911253a199432d88290ae6247c3dd83010b8a2b9ac71c69f085a0144027807100e6135ca0a89110a1e243434b83e10b5210ac2b88617060163862bc8300b1bf17dc32997eeb1bb06a485358db854a1dc4c0e539184924e42c6cc04d00a2133abcfc6292f3d51bea3780c0b1af491c93a93c2b1a30bfc104456b80a215aabc8c20325f21f6493992ea84fb4decbc8827cb0c711fcc31480fb0b6209213dc80f0eb65dfa139c27b0b3e09ca8dcc5f32371496e2f5824b0bae496aa23c503288d63367b486b31ed95396066945f29c9632e23c863eb0ff17f422e578988de61fca868323104a5e22c01c3ef300563261e683b6b0df0afc31d986eb173185434652f98c8e4be2c24c6b31f65602634185b907fe6022c05c683301613f298ec68308fe142432a931d309162de31384f10d75624e3ad8322b01b02d42144bc98cfa1a3440d8813301a2f229add35b0645623e3bf881928255de69f3950eaeeb18e4bbc555b849646e68dc97750c2a556abbac6a10c1e46e2b12c5c70d1915be3db882b0f724e5430d436f8aea15bc1b79774a9db08f40f8523d859a09641a14029805253b491e55cf8be64dbcb1287690c1e573ac43ce8d20ea06a47d358759f6206a474a52f98bda4be2c23c097005d5f6e34197daaeaf188430c86132ea661d4bab868cb07700f401d82f8b06b0a9c4c957e18b926072be0c6fb0d96015408d57719d163e940d49072843b011c10e56e78a0a4d2ab4fd343281958c60d28362a71b1ff49c694128b2b0cdc2ca5625971e4d0c9b75539a16e1acc85a55178b7e108a93dd27b0a3d53168ac853921a951f60748285306949ee40a94c0a4cf09a407082628a7b089c29e52358a3e038c06f8266a3634d3ca3e50e18be217cc56f502782fa611ca484bcda5fa4d3212fc5a504bd2f2e99983008c374d34923859f0c352f2612697f29783020404281c0977346c48704baf81fa0504a9c479f8f3e12a25d1c5e526991f7e32387de973762e4a234b5b8af2625a591d7e10f692b9e2bc989894f31914c1d49ed903a545a48dc5f92c49104e04280830b1e19d212fc25f08251f4e1e783b68e970a94c49463f87f2142c27a451d8ca219ca180cae7177211e4180863f179618ec31c8b23178204ac24b8a79072217545cd85050a3a1a4231fc30115ce2ee423c874b09f61f4c268863f17365f54bb88b23072218f45e047d395ce2ee423c95c909262c8c0c6863d2e222f0231fcae7177218fc180860f13da06ec3e98ba30a162f3491a924692331b4c29047d394f227b40dd98d88e9729e44f681bb15ce2ee423c85af07f20fcc93f8ba30e962e6a31fcae7177211e4a3087ef2f0a623c5cd8493092e62dcc4343018fa6499c5e58301173629e44f681bb15ce2ee431f8b232b9213442908b5b3196192c5d18c03175d18fe3e9926717960c045cd8a7913da06ec5738bb908f218fc27d85af07f249fc5d1874b9792632cc5d84928c7f499c5e587d306022e6c4f681bb15ce2ee423c863f092e06140c698d720ed18fe3e9926717960c045738bb908f218fc249874b17820634b88463f86ea1f4c9338bcb06022e6c53c85d713da06ec268863f0a42) (ReplayFast.packedGroup 6 0x109c07696f4985b0504ab74b33885a11a23d3cc83085a0f4c07a8468874714bc21692c919aa335c66e852d0a620f4c1c98401083a30b4abf86e90df618c41d18c750926066c08796bd19250e8e3d3841d007e123c66c83c10746324c24e814709a90e8e0918127017601349e893fe8017320c297800b074633549648cd7087a33721d1cc830a5a14c41d183d3083a0e4c2008b33187603d4640990d19413206abf86e90df654d40878cb5030a3212599c3d3083a03d405d803f190218ae02886250c6218cc31593ff0246124cc7394388747320c05d880301760e8cc9081951a8d250e37580aa874716cc2dc86310a5e4b2422c96650925002e05d8c830746341c00588038322647a005c00b1a0e360c1e183951ac2321c2dc85b30176115c319852f0a6635f440498f5100634c4b468cf305f20b5c59948038a5e250c01f944d100535f66c180430176345cb40822d2e765ccc6be814d01861b7c65180fb0ab95cce0b185b90a5a16ac29883d52e655cee2dc852d0b5614c46cb83d502ca5cce1c9964f884e4ef607681c09b2f18943394d078c6203d466f96f50925337e07a815d03811dce0ab95d081870504c54400b87ae002c06c80dd19be10746628c32801714b429883d70726100400586e90de655fc66f80f5083a33146198773018602446158c818c6207040c28c3582ca124a3b9c26b04de6284618400b8df614b431885330ee6002c046809119be107461581850312124c613866b023a53b464047738ee614b429883d70726100402180c30de21b9c0568cdf083a30d2661d2a1277a070261ac6fb0a5a0f5c297858f2902086c11e8c35185e00d4b9a8cc3184e123c61f4cdf987a06546a547738a5a14c41eb839304d662843b98d0704de345c12085b90b56109c07682ae998b14b429793d499870f04b9d477381ea593c0e043a38a5a14bc2988cd707a610741c98c2d080200c404680d9015a1ba437286ef018609ac1d198a1198a09bc9ea8cc687471bec3b9804319be0f0c6618cd9091e31d40878c93074633240a5822f0db90e8e6bd8cdf07860e546cb83a309365872661c3c3008618c4268973309263324b2a8cc304525d149af8c92b24708540ef59218176647aa23c6310a5a14c4a238392b23f16e429685ab0a62109c1c98073289a639609198e4b23b17acb16441d8a5a14c41e9841ca7c718e42e693e2b227055ca9045a7809a042c2d34d6f8c62124a6aed5730155320ec7984d71905350ebff8a8c9907644c6418d5d0c0606346a14d6d92ca14044c14d5d9ada144c6b786b31ab9646e0819312b19314bc29898c8b08f1b9cb4145a78a6614c401c9846850b08cc14285a6b233023c07080aab22f1be40875085845a4212c8ac08d0155644e08b98e8b2230a1ca2f411b81fe046ac87c04704461b62006c00d015564360ab81c0b21716e42d5842305d5046e0a4811a840b088417f8204b21318f431d8ab098ab036c0718c54b1cb00ecc7257ad80765eb2c81d903034a069c62559078096013c14e590589ae19ca67dc52f0a6608cc10a4c99993233eaa2bc11f00920f0ca2b5903992606ac627590182d64eae28093aa99330bfc64c58ff846e0852c7ec52d0a665d9417a58fb992e32b42aa8ca0b1f302140438316b1ef33746448c432ad232a2c7ad8f51ae1365e6cb8cd49b130f0c1e08d88b1eb360c2aa8d069b2f33142aa8cde9a1b34346cb44b182be12c26bdc52f0a665912686cd0d0aaa35eac79c631092163c611f97a099f3365c6b7853919f1334e6698cdeae3b16ec319971cb1df14b429783db2901617ea87985f2ebd63b66168cc704c2330a658c26f036131366488c4d035232c2c75ccf504c23102674cd0f19d2098461a441d883a0e4ac74c631092d639e2978531096a0edaa05d40b28255c76b8e834099a7334c66158e5832206149ff4c1589fe3052c70c5010a0a2f6ac06c5b90b566032c6cc3dd085561fe299853130fd4f8e9f1853a97e7178c2f38bf285b70afc16d4d2599f234941308c46b14308dc2d3589d8a5a14bcad1c0812b4561feadb86029a6f34dc66f57ad831a048c0cb93fe9a5b34b4666568d8a5a14ccbb2551d84960afc1ae98a128594dc615f863d04960774a16937105b55136318944787aa124aa10c00b2ed55016085968ca76f0f64234537d87b24eda992c5c72649484e81e8ddd04c2418213bd56504ed3f66152915099ef45ac87c82611c51244628c92128f5f0a8415388c28ae3135c33644b185de0c5a035c06b00da0144025807309a212c449187af124e4df448985710f9a11a4361921c8ae301b4028804b00e6243423584ff08aa15c448747af8962248c03584d119ee2444a02890d0f5e196ca1047af80a201347ec9209289a127c48993f509fe1ebaa10c06b00da0144027804b00e61994235857308aa0c048fe839b121d501667b89110962248c028804f282a196c332891f279e15cc2f29311122e0c0441485790b8a585a67bc06b00a20134a1044b180d6014402684b1122633dc23f8651099d33de258891326fa249c03584d11222190c2e7890d0a0a33dc48783f931d133de67b851aa6fb01ac0368051009601ccc6f830115ce243c2348bcb122248e61cd91fc9797195423f98d895cf0fe4c3f47cd8bfa0fbc22e44b189622434280806b00a2012c26887cd121e0fbc22e851b0bfa)) (q (ReplayFast.packedGroup 6 0x18aa1eac5a7036e320c3d3848f288e100400583d518be310cb328c3a87ab002c64187a7091e169c61487050b56511c2dc8427036e1004297880907aa03f408781a90dfa59d4375849b2afe317461d43d599061e9c1ea8c351aee639c6544c35acca3284b5e8cb48747002c64187a7091e169c6149447036e0524019840100920e5436c83c30c56317c39586e90df6043c61586651976364cb5e83a29857365465796bd197d1cae0058c830f4e123ca238401036e16ac2dc84270c56317c22e852d0a6655fca84872b0cca53b4692472b9976319cba08d928c57311c3328c448b4f002c0db845d19061e9c1ea841d0e56639c2d38d71196e0124ac786fd1a2e18ac6c2472b9906107461586fd001611743d38d17194636046c280452cca35c4315c62b001606dc0a480330cce360c3958c6a985706dc0878ca29853320c3d381b700161be4ac7848f288e1004613810f1852107465b85a7194530a63d38c2b18525af46214c3187865692613c6e70df230d2395c45d0a5e14cc10d82151a4116ee22e800b01c6345a0dbcc830f4e06dc2479665191106de64187a7091e3214643800b08ba320c3d3848f18f606dc645866b06ba31f20dbcc830f4e123c20e8c270062002c024845d18f6038ca238401045a0f0c3958c7d1af616ec63c80eb189255fc13786e90dca1b7437781b731651cae22e8c830f4e123c63d835d001516ee1e1845d19061e9c2478c7b045a1074613800b0092038ca238401036600fc0b385bb1892012c9be823b18ee09849b0819b0286501463845bb99061e9c24783d502ce00fc95c8c790aaa309c22e8c7b288e10042d985bb0a5e02ecabf826f052e1ba4460872b011256a411d81c518ed2a7e0d4956490131e9c641852f153e33544048cb4953f316cb328c64901314bc66a97411aed117664187a707aa16ac24794470b722a7c2138cc5001606cc01f852f08ba012c66a82852d1a077c6189741280a364c6bb83c331ed117622e88091861317e06f958f2a565bfa618cc830f4e123c54f98290015117662f85ab19061e9c24794470b722a7c21380f708020f542d98c65188655fc23486e908ba1becc73810f1951202662f8c830f4e0f542d5848f288e16e454f8427198a03dc005803f2cca5af44048c2518ce316c62583c32ad208bc1118c5729aa314a404cc5f19061e9c1ea85ab091e511c2dc8a9f084e331407b84010016036c4048c3116665592618d673188a30ec61483c30186088c67d8c309013002c06d81490066320c3d383d5091e511c54f8cc5080214bc29981a918520e8c6568c9f2afe2024373990f192d317e2d58c830f4e123ca2385b9153e109c07b840107aa002c6138c8908d210b42228c492aca06a40d38c712d7a31ca54fcc830f4e123c20e8c870016320c20e8a9f2d120524640818f0a6614b4bb287a707aa33cc62f8cb700863604b328cc51ae2360c11483c3185d2a7e00581491902063c0778c83083a1e9c1ea848f007e18c4319804b012a0a1498980fb022a056cc738089153e35c410d824118c61b7c1e18d829903320c20e8d4a98d70f0c9714c63837e002a630c52d0a6607c46734c4181d2644261fd6cb0db130d6a1080ac985f03fc36f4b7b84864daa401c04d32351e9e0058c830f4e1074b3647a78f4e320c1eb800b198a200c68c85191a35200e31884930246049c09b8c830f4e0f5c2968531072618c4a69966b0b5616e42138c351006002c6628c4f080214bcb388c2f18ba2dec61f835d1a6930fe3338d8a986b14b4297821b0b1d2dee5bd82610a3233d25bdd67326c20f0428c8d74900730fc00547a78c62124c0938123026e200c31894d30a5a14cc5bd81f5001614bc64183d32ce2317461a8c2f2ce6107461f8c83083a1e9c00580db0a5a14c41e98393080214bc299957f0dd21b7410d992296f7200c31884930246049c0058c83083a0f4c297967118ba30d461f8b7b0016037c018852f19060f4cb388c5d2ce614b429883930802107401f8533009603ac01780890116086c6204c4f81c6037c6194c41985e1b6437380ad187f30fc28c8c40986b36246b983c91af130be0a8814319492dee630851918c52a7e02480471a09200eb36800a8f4f00d40188c2e8c570d74698400b989e002c315815d2ded18aeb7c8d6e874732b41e18ca080170e8c627800b190618ac3d3863118691e9e0e0852d0a620204640462b807e16ac4018193030a180c0c883d324fe639431587a68747313c1d18a9f2cb2639254fcce118d50e8e62780e72dea320c62783a3189e039c6358c8307ae331429685310726199c2bb86250b7218c4297841d19aa11a42c78445046e08f433284f5098a124c0aa8d8719ba2a7c6748d07180a2dec1538c989a0f33a42968d0717f22ddc28098eb1931341e31c988f2fbd2a7e54c8a9b153e14049f14cdd832648da627cc83001633746274ce18c6219942494cdd99ae0f4c0758469088a3372635c00b18d6338266cc24325a932061c985b90b5603d4b1d4c6b990632046354cd588824b22640c48f288e05942dc85ab2ba6593a635cc83286a320422d8c6a9903189433843a387ae16e4318852d0b5614c41c983a3092531d69d9866e8f4f14bc025804f18b6319c6318c530aaa35b21d1c191084d002e641800b0746320c05d87a7100618c4249852d0a620f541c985b90b56) (q (ReplayFast.packedGroup 6 0x1e401c807b084a11a41f78429056616a401e926927de01dc00b894d12a618e42bf85790b02253c2b692b10882379c8688ef51cce038402180c302723dd24a9c075003201e4159803d12be22f444a85010546433a4a6c8810d0e1a7c03a894d0c7215e429c894f0ada4ac44a9494f929e58bc4b14953807e1b148fb494d910217944a6895f112a190c91848818032230c2f98881007600fcb4a895318561e9c4b34957a67221da498c6432c59241e12691b89103227400c803d120e230c49a926912e618e49b2891d058e60ec1508880920f006401e88c3126a238412492690fba0a84bb7897291ff0af443448fba5fa61aa47cc97310a224d247ac813111b4a24927861a910f20a43dd988891030c24a054851807a00fc2ed85508abf493c3a144958bca4c52233c9732622253200cc07700ea00ec01f807900f6157cb4a8851092a628c3d3894d12c2256c498846f0032119c9fa4851807e00ecb4a8019007a23fc2d388f90a9e15dc4818c090bca4c44b0b8828892b157c428889d130e25cc00c8645007e00ecb4a803d0a5a153c93485510b0a254c49a85ad12fe17acc1b9865185618ec48e896711c20b1c23c95b90929214644088a110a22252440c019267a172c00c85e510521eec98148518032179401f803b2d2a00f49348887110230ac3d3888c908f0114061455f9866006401d803f2d2a211c47c8643092e11b423c88fb12064c44412931f27ea23d44ad89070c72157a423c0190c8a00fc01d9695186a209c412939d263e504c4ab895b0f4e126424b84d108da211c4a584a7025e2142423c46d003219149fa892b29b211b49fa884692af00ec01f896b007e00ecb4a89570032191401d803f09321344a6c8862986b1f9c00c4c33986600fc01d96951026493c00c88f92622240a619c0190c8a53da468c34911a130ae1f18503074d30a630c930492b701d401c803f00f6177421287098e1210a2485d4450f6e20749aa48698a4a4f2a00cc019007e00ecb4a895b10d2005c03b813900ea07040dd87a70a26587c4854c2589fe4e8ca224c098b8617342e3981b12e524862e38690922b06ac7b44897869a068a401c627092d006603b80750c9a1cac99581c1069e540c12a803f007617fc01c807900f612640cd866505725e9c14c80192d2e4ada3d3c03f00764fb23c2cfdf2a663d72395c03f00764fb439547778376577a3b2c229078e55a2395c017002a060c03b8075271d1c2eb2584e68e130fbc234462b868e1cea2ddc915314624822d3c8ff3146241a2b4c08d01b23574c59445d8a4a1cf4398942c883b1d94baf40d1809e012c2df85b50539028602380431f863df472480a108ba03446df85690bb647bc2328f751fae10747c88261112e14e47e5841b1f7d15a60218e491f863f2c1e6c0eb0799119611b83d12b3d03467e180431c921174068967a84270f2cc4640a18086392405080eb1f9502867e180471efa32ac0218e4908ba0284068c4411f9502860688027004a027c050856904260ed222ec0431c92011c7be82911f6d10761199542879b0f34220846487ab55dcb50439d891618da030c05300c2077c0c881971999018600583750c621244030805319ae059406b81c080c3035c00583750b7216ac030428580160dd4c7941df80160dd4c74406187b210a4235405380a6037c0ef80db184a59fc61c828724ba310a029c0532d12002c1ba990a80a7014c0ef83a331e2365a029c0db00a60a1462d800b03be0e8c63385330a5a5d9462885390072035c29783d900c2312c67d8c530aaa25c49d98c5705fe2e1a030c3d90016036c029828518b60da40ef83a318ce14cc296976518a214e401c806101ae01340ad80890466314c2aa829b0efa0df214dc06100be1ddc2c1428581b6014c14d843d18c9014e029800b06ea012cb2898e883e71914160978880a7012c01c80952626077c14283a30a6614b4bb2805301ae18cc0f9839d01a209ac1438811083a0a6c1ea845d19dd0f5607d800b0b7218c42978c91192a325c65098fb038a0da4ad4830109f60f54394429b8a5e14c414d445d883a025401c88032cd232240058539009600e404a931301f6017403080d701721004ac68381001510760ef809501ae0e740688287074635a21cec095088a0e721eac00b006e14b429781c50a721b240b78c08873b077c06b839c87470f6c662439d819a0a1c6b241f383e60694ab08445197107ce0ef8095009600e4989828501ae07cc068842d088a110468486310c6604b408a80fb03be017406b839d2cea04c46c382ff283208fc69c439d83be018438487851aee04b40058369073a5ad46c38d9307b233120f9c1df012a012c01c93130c6218cc0968115050e07cc07d81df050a012c02e96750262126cc648d0305fe357c69796a3047e057c9be8d6283e7077c143826b032e012c14285330a5a5d9402f870b0e5a07cc68085330a5a5d9401c805f01ae0bfc6778d2f038a08fcc77815f040e02246b483cd0aaa357a0f9c72d1a025c1c67641df989e31540258039012a4c4c0058375036f18c409184968017320c005845d036e313c20e85ba836f002c64187a7091e169ca2381b702921174200852d0a660f541d1821b0c56317c404872b0dd21bec08f810f05a630ac0f9866503be35ecb304809843608b41148c608c571e9c22e8c33045a) (ReplayFast.packedGroup 6 0x2364442892b00e600841c98479124a47ca495c8d908f25184492c9250a2d2476025804d1f923a9c0d4851e910b221446c804f009a24ac2828935295248547e491170a2e20fc17f919d0cd2247249ac88512561414037806d009601347e48ea703826372495c8d9125a50dc42448eb80de01b4475488591b201bc0368051009e2214496886728b207044958517109e485485491fd0a320e6c90788590cca196c2b9491d80a2013448e492d91b201bc03681c1037642a428b892b88fe249248ec47f12392216425894503762e8c41686d506ca0a9c44248eb91d6070485449298bb25d9a492c051009a135c48ec6510995240ea2c8665291923e691b818f3029237624e920e91b3145446e88d891e301bc03681c091bb01bc03688dd0382485485488e111d7012c0268ea911cb06a47e548e190aa140443348dd80de01b40e088dd297a215246ec01d0036012c02688dd109606ec72f90b5122a13fc7f1892917ca060a46ec04b009a485427f90a91d523f2c0d488492faa17741f385f10cf2007c038927f069207bc93494bd107620d442288572ebe092c2cd85d125e9236628a806f00da007400d886b12de485427f8501127a264491b83490382060c49381bb25ed1146228844b0b812356259938291a3039c95048cb82b204dc09d84c12b65231e9cc87fe91870f4cb7548bd87861caa45cc031187d22d60d28132916317142e38b8a915b0da41df837c82bf08d40af82e7062d22a601880d90d99229623b865127d1228600a86270cda5c541219022913b00549169290912b0f64913488181be5bfa43ec0330062369a43bd3bb05224a2a439c5e70f761e64a2d486d87c2179c2184863813a498a202c5b508f213d42218601148616d4b7d817d056210122b8c6510ae120f62e598009073092c15f81dd0c7a174440d881910264f9c39b874725124994131926705b60b7c19183c70456052c61747afa1220d748c747a7878a0dea39dc15931611cae01a952e8c57055c9e845bb828e04ca22ec2570196029a03dc5970d2101e612a829480ef4d3c94484ea80eb005404493b32b1500fe00a80f7252231d201ec015009a4f8200ac0150e5500e61529108802b500400a40198c7661aa00ac0750072262c03d898f0032232c00a8dcf10361eecb708577007a00fc03b854f12f501de01c8019119601ec4c78dcf10361cdcbbf88a480eb01dc22e807480ef01d400c87af113901d62dd807b0032218c03a8079056e01dc0e081bb254e414a2ddc0150b76373c40f86d506c20d9418581bb107916ee00a863b0b76005418589028b770d84a05876b296a23e200bd1670d66452200ac03911d6005441c801900ea238445482a500f20adc03b81c103764a9a00ac019115220e400a8075019a23841528079056e00e44758077002e39c405e88d92dfa04e47c281a90382414a2d3c08d27b1030ebaf81dd25124de203dc01900ea01e415b80190b4e1ebc061807b2285169e44e807b003221b406182a52285030e36180c280f70d2c03d445d80321ebc152886c80f70d2403d442fa6fe1af213dc63d2a0d01ee061864d0d86628c00c807900f6506c1a896ec818700e4c51897b0032232c03a807b114a4fac150827b0186077447597d50e7611ac202c353229109ee01c88a5314625ec00c88cb06960d24475827b1249030e01c80191196229415093eb007a431201dc539218500e601c831900761174152801900ea01e415b87a7314617cc061869f007a00fc1a990c7228a10143fa842f112a61942d3442f8b8a14e4c114405807200ec2f9924f0d4610ba01cc03b08ba0a9400c807500f20adc3d385f301861a7c01e803f007218ac2dd887d06a623c48639145267214e498b4039807200ec22e82a50be621cc9da8876807311742e5803b04920a9400c807500f20adc3d385f30cf200e401e803f110243146f691351a2222840ee85392f260f7c20288d50bba10a2450c7a708ba628c06188dd2f02169a440c7a70186228444083490b75228646887a69103117401d977f0e6221469278ba288bb006403a8079056e1e9cc51803b0be619e401c803d007e25cc428891d0c56238444e82490ba24ff40ee87af298a377c86490c508ba1a5420283df085224d2428c03b0be62274c3289028f4f214400c8075007a01e444082b70f4e4352440c0c3130e0a9401d48518186261c01d82a50f4e030c44088e510a22282440c01900ea01e415b803b0186261c7ec869f28020d4a428c7a70186261c01d85f30cf2006403a8039007e01e412485cb03ba0acc4bb91591bfe348c44088510fee24e42029258910300f401f981b0a9e170cbc647a78d3e1b122c0c2bf2ab9119e78485191e0d00ee23380190186231c46185e510da00ec1a3858080770064233886d1186179401d803d2502160645698651161119e00c88c3003222a406188c7314622f423381dd10d9119e00c807500f20adc00c80c3118e21b400c87a7117200f4153895b219e13fc45a442f8032255c43640c3818600ec01f849909a22204b4a849708f2119c988842f1295119e41586d32b85030e44085c7007600fc0619695092e24ac23c9311125a209428098bc818700fc01e92691102171c01d84972d2a11e423398890aee030a233c8810fee1fd4368924f2622119cc62894a818700fc01d849708f25a5403a88810032)))) (q (q (ReplayFast.packedGroup 6 0x4cc2684c1d506120bd2683c5c90c191a8e35184cc9a0b1914160978b2ea6340e40986909a030f8cc5a4cfb810a533a67ac23d04860be2679c5c9312d33be1e2837c91f723ec9884ce9868a310a4b5c2bf10d11a86c418492800f1a8493a9482800b00240038005000625acac94ce7806203849714ce1a81e1f9a4abc9572481337636187ea99ab04040d5817298c705f46314cd1854e0a845794ccd8a5a18da662d41d195d32fe40f86d510361eec15298c32dc132ee0c68404997332bc923934d0f6e547a29ec22f0a7932de019814901c61b3265ac4b302a932be4158caf248d2b663278ad8995f20ac5d1864504d9161e3278587270132b6310831e99570834a0d4ca982561012652c09b0171328e1ed846a994318f40ee951d05b65b943a14c9f98ba115a64cc0b7259d325e0dd8364992b0a8cbd74c9181ee59241c6846892ff427428c91fa9127176c34285c104b60e1c017487b8c9a19c2438c34512fd1f6ebc28c648fa31f6c91f4541806a00cc438889310f618f415f87d10a813226361869a990f1f449324541806a00dc31e8540990b184c16f4c8382d25bea640c02d03925ed41c94c7985fe5f9a63bc0e1043e31d69eb991898e7085c10c8087005a0ed23cbc647073617b41f3846f0f2e10c200ac01526f931c600a987e98cf005498e4c65802a60222b5c0150ad5318e00a931a8b2b00542ca4c61802a60ba62fc0152c7d060600a8180890f00542434c5b802a5e1a62bc015277d315600a971e98a70054b934c51802a4eca627c01526d1312e00a95b6989300549484c47802a589a622c0152975310e00a94b8987f0054ae54481802a120261dc01526e930e600a90be986b0054a1c4c33802a4ffa615c0152465309e00a93629813005498c4bcd802a4cda1f8c01507e10ad600a82b4979700549894b9b802a4ae2573c0152581263e00a92ac805f00540174089802a02224c5cdf522ca10248aa421d84c208724c3ce1304c2439a4bfc0152e3a52da4bdc68130991f6e3ed929c92ef0d1417a48058a4a18f415e880492eb18c4313862d2f2925ce5e6962492df00541ec939692d700ccbe049678ba62e6a4b1c0df184d166631a979e843b00d410e425f8b32097a48ec5c5123925862e8977a917b012445e495f8d0a532a4adc5cd2ee90dbe2da836e92af141cc3147df8bda1f7a4a9c1412b5d1176075970a87f70fec22e495181b65cc24a7c50b15cd253606c98b281430114050494b8a122f2a397c3c30e5d24f62da98688b4319ec2d0493384a65e8a48ec5e326e5246e32b891a918318f4b3b48bf8cf65fca455c5cb2c0921ae2dc973c90af0f6c957483d806e5b22411c01507ba09049e246418da249cc15f8cd10b320c72138c5dd257d02a6025805110d611544428271124a144c1fc84572e7e16dc2fc80a9118a0c94411882524e61b44320898924765d9c48f88e32ebe227a320d41312ea50dca3c8936815321ac028804b08aa249428983f9110a215c2118375084e09c422b85e1015220f4999882927ce1904a1b9279031e48dc45189790b96571a42bc04b00a221ac442827108aa249428983f92e7e115c2f080a9107a4ccc41488250c8249cc3dd96fb02d211e40be8857124601ac93f818d0925215e455893b0b92215a455d767063e4a0c15f88aa90af607446446418c82171cb16483d84e202a4435892500a2012c22a851307f2115c2fc85e112a2190c41e8983306e226a41ec27110d601440258455124a144c1fc84570bf2254498888290f765cfc46097e1127a24ca054c86b04e22494028804b08aa144c42b83f908ae17e42db973f0c1e185405488c1260a20ac369883d1306557491d8300907b18e445f8971286e24ca054c051009621ac22a8271124a144c42b83f908ae16dcb9f88850152183c982882b0da6185441e863b117e22dc46b84792df6409c0b498d7121922fe282891c907b183c982882524e620f4464923b2ece22cc455975f10dd20f6307930510521cdc30a88bf24765d9caae887f11a6493416c883c917f185430796fb02d205f4c6b89228153183c028804b10d61154138930510521eec39b89250a260fe422b85e12e7e221421380a9127a22fc46488a30b96092415182650c0e07542bb85790a9a25e245fc6392df605a40be946d0c2a183c45f98d7122d24f6435805100961154492851307f22214213827110ae5cfc91b804b009a2f940c7819506ae24e60dd878490af213c028804b07f2115c42f85f910b24c4441493e7104a5cfc41b87bb2fc22124442842306ea215c433927317ca5d9c41a88452ebe20ea42bc5c7286e215c2bc86390a7524d67ea8eb3035242da496cfd503563aca495c1a51fa923661a49710880b11dc26b849284e32494025805110d609c449e84550a2610144c8943724f25714453897d02d24e34493440580a2012c43584550a2609c449e892b0b6a2364b7d427190d624ac202886b125626342e485f9130a180446685e100960144027896f0cf613fc1f1911723f63a9c2aa82712fc61812495c04b00a221ac22a845707f2144c492c051009a194426b930891f301b400d80b8910b16a42d7845690d72214496886a91b3177447c4885910a2364496892b08f224d449c8925242924e642b884900e600841c9806d0036007c038840903e202e441a84971bca0774095883a926b) (q (ReplayFast.packedGroup 6 0x243bd837aa1932034a9b810ea18f064c20250bf814e00ba81fc6810cfe1b12813d027207e08b410f910aa07f409c87f8223225d409e110822f0456441a811c223045e40fa7f7d04b044241c27f5c57b017113ce2e084f3223d3f7e08f957b1159392625c89748f0b1e140d381a51c85245672f8915034a392272fcfe3122a397a7eec14302823b4a7ecd6fb27c93f0ec6a80aa9f7f052c36f4d638d86358c0b181c1314a3ede03f83169f5747d471484092431358e7d586c30c9a19c40b28d63274251642d485af0bba084c35d96fb2846070428880f501ce22126b1c6c31ac53eae361864d0ce205949d094590d3617749cf81c1032a0d2c0c9807f01ea07dc8fa8e2921f23cec67b91a324320b5c2048a48930f261c8a14f7d89fe53f23adc24b278e1d6c4554f7786ea5c6a7a6c385005d017e101839b00bd18762ea82490cee0f9c2fa861d0f9e1ed440d93d30c2653ca30ec61d0c224bb2783c3890a9d3bd61e9846a9ccf18a4337858b0b1a0222726c24b0baa62e418e480582d64d3c944948f24a910d63f38645100a209213ec5c90f761e3c20698950c0907ce1a893a483cb05ac0f9405f817a17d49bd827d0ea2169421a401580960052006c9530dfa1bac39181e703ca017c0064de787a6489a6f1c1c903dd377e31a84909b7f16e42d984568147027405182989b2f365c1e183c7228e45148a4836b2d9a45326cbc143008a037c01895690db23c04247914b2bee45126cac0332b31364e2a397232d75362e085978e9b1356ccb144d87893a360e07e957c9afb4e240b593a6914322842494d77b042147a6bac5fb1f55129e9d78363028605442534915834e24526b9ce4d1fba06a47a64d6f8c02114a559c025156535b60e782149acb052c0a78eba8d2f1a5c2d796fa9ac303a40444d5f9b5a03847824d479eee39ac81e8feb21e25a2c87d4d318bca61ea692c3752bfa002ca044ab380460b42557c5f914a12ab693a8ba29547013c11b808895374a1c5d14a93839607d2061c2bf01852a1e1259872899319442644a799d5625347144a778b6216a4c834a65806e00d40188de294a3193c2c298a6805700ac01682d08f3b0a3c3ce85c0868f0b1c1a397b08d13165c309868909c925de1638977292128ee31d8a7893470ff41ff802e91334b1c7dd47e1955e00e45598a650c8a4c1441686d50fc22944185940d13451f8601c8ab3134634c46548a9a835b05a4b71403980721b0c0d68a7711321f8452882c724fa25de1a282592aad1f863f08a3b134606ec55899091abe1dac1b282a5155d226601c86b318851f860d68a7704aa0d3c53289a311321f8455881bb3212490c6af876a91331b0c01c47e1a4fa29423cad567290506b601c88990d8619345589505035a2a8c4d181bb08f220542828a8724f205ec0bb8c7102d2205c15d8c3b294618ec52841ad80721b0c55895050a021a446a388128073310c3f086550fd62a4c2848aa3134600e451d932b14ee2abc0b581bb07ce179c4bb87170f2a1efc0d684310a4204b41ca84d1261125de93986d124a6520c6b08ab08fc3310c54d87e11546142c53289a3025e06ec43884612752605c7b648719f9a54f485647e1934600e451d8a65037634940b4816b2a5a29da01cca65134625dc54980bd00722ab410187e11aca2a8c324979b28462a6a01cc97710e235b401c497794ca310c28587eb12ed34e6a9e8fba8fc3299410186490bde310c284850b15362a4c09792f907361e7c3f086210eaa53ea438d3a504d621c41a849779a722a8a438ca651886268c4bb850b0fd621c45514977934647bc1358a65152635b405e80d51d160c2c52882c712ed035606a80d3004a01fc108403993462a4c05e826b14ca00e455782b1054a44c473f82ff01aa034c7ca80232c2935b653289a3152602f413586811aca2ab42978aaf05620a9439d8f951cfe51c40698fff01ce0694830403984d62abc15880389acb09ac2a9820313ba39b4a3880d501a63fbc011807d01ce04dc82681a51efd357e93986d11abe1a3a6b1c1890d353586c528a509a63190c0dd9247104a20ac93986d10da634c4558851f1abf14142808a87154649e4ae2816924a629da698c1bb1abe190c92388270e9e358453286431a620d2c5284d618376299468a8169246e49fc54385af09fe5bec5514d5f8c8654fc9234d1f857e0c72682c3fd18c932fe2828d0498872abc6af8a771a3e2a6c326950314761c743618ab12a0a135c6218aa30a0232fc3484c438b9e268c54381bb1885357e557871d0d862ac4a8289a314ca06ec16099011546173c5438d358a0a205628f88150d21347e69a8aa3155e1934a818a3b05620a9468f913f229a0c9c40b4d35955e1c743618ab12a0a140434888131abe29dc69a8a649abf2abc38e86c3156214046a3c077134534e61358d3906a221c44d14d3984d62abc1588fd890e32a6c325846f025e06ec438951b0e9e1db49214d3588de1b0c5578ab1134606ec72b88709a6304bca8d4c438b92636a438ca51068a21c46448ab090e30d1444c864d10e234c40b48c429a63226432688711a6211dc54d4d31934614040dd84e70f721c6c0d6812f14c934be1ba800a99d333a4a694d25825e11bc0d68717263e51142738a870a0250545584d21abea1ed21adc6c306b5346eb84933c9a3301f418b4d178bde) (ReplayFast.packedGroup 6 0x37066e0903b1ed642848588225201137060a4811f054e0aa437e86eb2a1238ac70e8dc120130f044235007a596401a01cc2a70071401e4238f6c9fdb4b8c63583c723e13f9e7ed81a91d713f5e11684bb18d64b8c1e492029f9f0f244234f65811a3f0a050c3c901424b8a796c04303524b8c1e48fce9d6b3ad478fc1a91fad3c5e629802f038e0bea762c1a91d893c460a681411ec93b0e0a181511d853b661e483c31e593b3671c808d1b6134ce7668ec91e823cc4b458e3a8ac3000469985609c130a9c152886e8e1f03d40b1812b1c120f64235965d279e125c31a82fb2aae08ec00f870e9c1304aca6984990c6a0f4c17d823b1c035b6cadd4d3381ea4a822b0c0010256068c078856107b2059c708846b0c6a4f3c17d95570476007c04445618256068c0ce80972b761262051c6811ad5003613087e08003000409582d303be00348ce91a31a663c547dc80a30ac20d2c0ca81890d8a381c801864d01c203fc047811d0dfa1bac05596d704c2464480390dc8ac300340009182814704ac0518001001a3c5401991a3045a0b4c835944b0292047c37e8c6b232e15841a586c519cf4624359919e8ac315849254c6b809231aa006cfed0002028c116812b05a63c7c00690731e3646a40718149023e1bf43758519234a0f641538ce71c1a54240558401011a11ac0758e8a99cf5974078818f232a11ac80483c708020022006cf1f069604ac0ef8001014608b4a6682d31f721b141ec864d09be10143408e250336339c0898f4f054e3c447008dcb1db20ba4a90902b001a3d62700c2a705a6052408f86fd0dd63804055808b0305380670086b31c113c4678886b31e2d0036423857f00193b660ef86c50d0219340898ed89e9f04ac0ef86810c9a044c23c881702f618fc230846900da30ea76cc05b1e9e3a3e83390a31eb13896340812b03be597424b86351e8e0be24a1c14d0792047c6ca86fd0006250a673c0e301c2372a000cce71db2052c169811f0dfa1c8c375812b211e3ee40b282a705564ef4747834b0312000480f96831c5100060ef82d3207e1b143268e2501626464055901b000210247f390072031389670a86b31c493a3e70780ab03820234747508f99ce3fb607a96f51f71339e1ae8ce71fd9401e244984a9fdb42b483c834b0d8a421c35990a89f7304ac8034ce79db2052c169811f0dee1e041ae80a302563c7c1a58fed03360aac169814b023e1bf480386eb211e11f42448ce71bba42dc84d84091f71339e169814b023e1bf480386eb045a3d3c15390fb015602c4001808d0802339cb5583c701d6396287dcdb51ba2428e1e38846a11f052c169811f0dfa1bac24b908f1bba0a9c05580b1011a10048518e60a11f125c0ef814b05a6047c37e87230dd608b4362864d09be1014340984b2a420a9c84780ab0162023400084011ca2428e0758ef4a11f36d46e38847204b15fc0f35007ab0a19ca7f6cf1f069604ac0ef965d01e2126424b83d90c5a18d4313847b08ee11ac23482f9279e10b47a391ef0d8a4134a49909b2d6a428a7dcc2a701613b660958fed06963b6479d86c51e461acc79b4ed99db2401c7dc90158c4e19ba803ced901ea3fb41a586c50c9a5bd43394fed9db204ac78e8fe9a49618d47dcd5d329a53ebe15393609e9f1b143268c8a9e8f03c42358469279e02d42fe8feb03920ad403881f09db304ac1ae8ee71dbe3c7c1a586c525523b62793c2cb0256125c0ef841b2e5630ea78fd24b0c6a3842749c1df0d8a193433984df080a1a04ada4e2f8c52322a708c12b034632f6b2e8496814732f41a580a3235e46346f486c4814732f41a580a306ba423c85e92ab0d8935aeab681389ad303c42354cbda30a028cbe94c8ba65219ca2b0c0510256068c2b0819c8ddb12fc09e45618c6a04ac04b849706d6314a051c12b05a6028c78c9185032a06247059007234e038407f808f023a1bf437596ff2dae10048c991a1024303d477a40a3991608ac6b5812b05a6028c1a581950312077c6b48121021e1bf437582a70556211c1de8e1129a638bc2b099190dda3fa465e90250cb6612a717c195069638cc36286b31c5d384602786350c4e11ec23b82f925c2071c94f95e5056a15b41fd83b282433d2c7a386b30d89028e6458d6b009e04ac925812105fa18a431a82c925c208c494f95e50ada385c05182911e3e043c37e86eb054e0aac70899151d25028e14f812b014635a6793810f0dfa1bac1538d689c2f04ac3508fb8814704ac051849706d600ba6b4ce1732324052645d4cd02560b4c6b48c8b0296047c37e86eb1f5e06540c481df054e0d5434090fb1b8264647a74faf9fda3eba7dcc70f29a5322e6458c8d21fe3b1a6b4cd691f713fb60ab8121026d35aea668d6b231a0d548d78de98d6646aa6b5cd6b053e409c1698145220e043c37f8759054e0aac6f4831185fe0c426f4d10d032a06246f48fed011e3f0a883d4cd02563c9c7a583550d663d1a6b5c12b1ad6322c6468ec721f7055cc584d6b85a643ec15582a705a6052c08f86fd0dd635ac8838faf032a06246e096831e9d441e0ab864d320a04ea6b5d4cd1ad60d547dc4d6b86aa35a60ab8d6b1ad262c287fc15706aa04ec09b86552b6543ee15382ab230a06540c48e0b200e5a0c07f86e90df60472873c3f1187d30be29194f280130524ac78c2f0dfa))) (q (ReplayFast.packedGroup 6 0xb4c8e582ed1885323e00685a7191b063c8e54c4381c638cc7a58149054e0aa40028d952e6e43f24bfc68102721ab4ad9478784760bea2d3c21d0cd2000210ec5a70002087409581a305da0d14a69847d03361264ae4800d053e0b4c189831507961e1c96b909d1ec63b7c6c390a48f0f038c21f8c4302921c8408f86fd1f8247e4b4e90ee879701441e58089319e03e22d3c21d0256534c23b819b1b16000210ec97f045a087400680010256534c24c847b08fa11dc18a813918de169c7b192d7214a211c6c380dd213a396cb4990a88b4f0674176831518de0c4c11682d302921c8408f86fd0f0e1c8c2d38051079631740448553016e02cc109802f0a6a070c2c181e3079243ca637cedf18873cd428c8f3292ff00342b0c43f21550876095818f012e534c23d847d043a158411694d308ee04acac284992d82003400082d31b163c742d383c30e423d8c3d6c2ab108d1c86019822d01c60524a2b45a792fe47e22b0c00d239110fe90b8519242108760278f16801b003407a92a1000102c608f8953029a3f42050c261016100462bf8d94801b087409580010ac20284334800d1dce0bb414f82d30b4e42f41168e61207a377490980dd011a02ac37486fb0e42004408e421d825600042b080a102ce0f64334800d1dce0bb4078965d043a2e6c24b92bd0c4e11ec23b94930626005473080dd200d003600085610f5a02840b383d90cd20bb416980e3191a10fc0198149023e1bf400680eb002a11142208c43043631ac904400d887e0b4c0a4811f0dfa00cc6468c6f01c600042b087ad014219a421682e305da04ac0ef8c8f045a387c25d92e3078e15fc6d8845f0cc636cc2a78e1b001a43b26d9c05b042616b42a64db187b211ac9e78daf854e1f82647c149023e1bdc37780e31fce38aa621c2d30292047c37e86eb08d6100471990fd04c2542221fcc8d18de00042b087ad0142059c334842d05da04ac21f80e31d923be471d8db3035202341308c42991b31bc07180010ac21eb4050816707b219a421682e305da04ac16980f1031e59740ef846b1736125c77684010c4e11ec23b94930626022400a8041191a052408f86f70dfa1bbc647822d1fd9323e0718e38991b038c64680e31d8e3bdc7948f2f0286089441e4c6f80020284095821d252a066a2d3c167087f0c4c00a421d809a059c1ec80f106260222050c7ad00021584176812b05a6375c21f80d701d6117c6d780a1043a36ec788811f0dfa387424c8db10a6a084a10ec87d1d763b3c7708da71dca38d4022822904c20f240a385a6814308741698149023e1bf439186f70dde00cc6d787ad087e117c07580d702561584ae4842d00020bb41a594d3093211ec23b96630a6a153464780a1087a3f5c63786c4814308b439180a11c8e3cb47564e47854e0a940f380c51cc9323e2a68535085a0b4c6478eb50a2631bc7f34c8f854e0a940628e690552079a637c29f0d6631bc15382a50376264a10ec12b0002158417687ad085a36bc6eb843f01d6323c1168ec308be035c04082e306960b4ca699585093218b423d84772cc614d410e8db31e823be425d803107920984aa2421d8a9a16bc2d48535085a323c11682d30d8a0874ade943b0aa60a9c79e83c90b061f9438f81e70a323bca10ec54d085a323c14f843d0d663b649698c6f13ba087271cd4411c570a940628eb89b5f10fc03e812b1bae04ac6d7819a9abb010c723443f887e04ac1e98498887f00043d6812b0ac2375c71c95c905da0d141a582d308d6124c0ef95850932066c316841b1de2357421f8f11023e1bf46dd90b31eda40f46ee80e12d3936ee6ed80e11c5510fe235862d1de24f3c20082d3087e11046dd443f85a6052408f86fd01c600cc7668fd7087e447a766d22b0886447a6aec46b080210b47738d5d1d993bc636285fd223d3b366d98ec9153e38ea71cc1590256124c0cd84772a41375eb2e84989b8303740708d989b633c4408f86fd0e4638ac1168db1108e0f246eb96c5206d36c66da8f5304c2079a6aec47d319d323e0718ec71b623bdc71c8ecd04c206a4621cd5d2de11eb6000856105c60bb414f812b08c24f042008c4307b2059c00a846901ae03c40cd86691b821eb46478f6d242637747b28e60991f323c778413581fa04d2778c2d30292047c37e866901ae077c70f84051de2198c40b4e1f806608b425d8c6b25c643c470f857f2d893bc6288922a8f5b19a464787ad1dcd37060b38dae991f10141b847ad81ae077c3d68c8d845a19a43318ec91e62323c02d8143107a3caa3d6cec7191a3cbc77b8143044a20f43d68f289b5f1014a904c4388c24f3c20080010ac20bb409582d329a6126423e847707a65974a53846900fa035c09c8dc102560004a69847d08ee01f409c80d705da310c7678ebb1dc2369c772822904c201141e4814726c1310e095834b29a611dc24c94a71e7e36bc36292b71de20a9c62181bb0af22692778d4d308ee57242884daf9e8214647a2421d9d863c9428c8daf1de2087477d4f3f9e86146479f4e2ba0763dac6ed822504c25cdc4234e1d9e2200cc1168c6b213e3f3c7b04dbb81c605246dd811f054e1bf471986eb2a110dc6a5383b306e2125a6e0c0331b8208b46dd8f11023e1bf4635909f1ec25a748194dbb845a00cc0a4811f054e1bf43f086eb18d615fca8488471b75) (q (ReplayFast.packedGroup 6 0xa5c8f7820f25460fc405382b483cf37747738fc31ed9031e00880010cd604ac24c83752b920014c52857708a6031ca1e85c70b59031e229834500220004335812b0932031c647847708fa11ec318862d2b92198418a8243000a0a7c2ff94670e4214440f3819b0796447cc67888483cf001406380010022323c23b94670cd6572409583150c5a18c424c84530bfe144421682ed08fa04e4c5282d3031e3344aff81e705d614d42c28ca50136317403682b50386351c11281e30e461bf40588d331dcd1c861eb959b197a447c0cd445380220004335812b0932323c31886350c5a0c541218c8108a638245bd40c7800a629400880010cd604ac647849907ae0dd431a95c9062a090c2bb80c7287a38242e3808908a616b66718daf2bb61eb2229c1a305f602dc6c940c7800a0044000866b0256323c24c83d7062a11dc31886350c5a57243308243053e32041a282ed1b2a066c0638c5d0b1e576c2a185ad19ee180471484530e422dea2d6c4610c02447a063c3d708f618d46af97c50b5a022415a959b018e03e26cac62d0c6a18c4335812b0932320417684772b92375c66895ff05d6161462e8cf70a26115267bc50f243933461eb8391084216b4a404c8187ae04ac0d182fb0a8e5204aab85fb190132f60788e00991f0044000866b29a531961eb836b042616141da47ad8f5a141466845ad8c6a5f146324011800a00040958cbd07ba16b431686350c4e18c423d847d08ee11e424482f9249633d426f8011032a323c704808901ea3eac2128e26991f0a7c661806d01ea039c1a985ff19ee0a5c2d3958886a7144c90e4011997a137c2d68635000204ac67a82f9091211f4318862d07ba533400298a50aee323ca1e8e09011200442a281eb21ce0ad471980b303365cac2fe8352991f32f426f85ad0c6a492c000812b19ea0be4244847908fa18c431683dd299a0014c52829f1b2a066c6478089054e20d44518891037638362e38db38a0220526cac18f03060274012801b2db603e4a7690e70a8a1184300972a991f01b405980e5056a07240f581c7052e17ecad147098e1211aa632c6310c4e18b42fd8d5f056a026cb95819a8b5b32f400298a5000215dc0958d95191e125c1ba85ad287a38242e38ce31b5e1634aee972d1c5516b665e80010cbe0014a11812b1b2a323c24b8189032a5334661807f00da03d407384270b5a519c2de83fb18aa61b462945bd9fb214441b68c648b5b0d548f2442785f2387c6c985ad0b7a109a671d4130c725532647ccbd299a0014000812b1c1a3824a11865f19c6387c1a98db31c6a11846474e358bfa544a6d9c2c9059604ac61d811b004e066c6258db2946b0a9c1528a3499a33344bff4e3388c238aea548e2799a20a945194e0d800a389ca3385ff1b2a04ac0008cbd09be62946718e1f0c66197c1ee829f092e36f40f38e0d0336597470e82eb06d60db4b9f8fd89c1b32f4000865f000a17fc67183dd299a447c7a78c8e9b7b0b2c0958e0d1b7a066c00d8257013a3c9c14b80f91545389e00294cd1c4d38a606480f89c4f0d543d74e1f8cbe0f7467a80af199a163a6ded5dd1b7a30ea145c28b08553876652809b1c3701b46294e0dabba046c6dec0711abe163a6ddc11b05d536ce1a886bd30ae1afa6d8cf151c0e3a0c7b28f9c9b5b3c6c7d28e0d1eca3a2a6cad24b197a000409582fd047a0b241ee8d950b1e151c24b4d95847a16140f84d5f8bf65fba1a9c3530f5d34be80f90ad034a3f3265ec00502565c542494c8fa3460d7485640058002199c000866500091c862df943083cf150c2ef4005800a0d2c00085770256323c17481e70022151c24c41e7800a323c17481e70d02000409586590e4257241a594cd197933966798ce52889169e2a281eb0b4e00ba67bd1ef0b0a4a7a65ec5ff08ee11ec318846d047a0754340857709320dd41eb85471b2647bc0f8842b03924b442e182a70fc24cb429f8a7d155226a440287ca991f04ac17c863529a531d60a48f108f5b50f42e3869110361e3c15382a514665c8451c45a784ae510c14b41e7800a0d2c362411b859618d405a8c3a802350f49968dae801b04ac65e40058002492c31a866529a5000614f812b05a600040068011000a407c6478f3b1c5203fc070811d0dfa1bac8e5968305da33da002cc8f023600140008011001a04ac16981a105da08740f38669045a169c63a87ad079215fc71096c521e531d6022822d053e357c7658dad1e663bbc01883c9028e098463a45a7845a3b046de8f7301c209842d34c8f800a000407692a098875f54b8897489287177c6524721a9ce34bc31b421d8cd2534a0f3c1630985046e008800d000204ac169901d1e7203fc08e86fd0dd6046c71380e12d06472413082ed21ed046e0068005032a4722008c005001a06248e580010cd2079c00880050236062400682ab0439169e7e389431b7908761168fa9108e0f248e141e7800a0624006812b1e39004600680110009046e0958405322500460c491c8800b00342d38005203e42b4071821d000204ac169921f045a3cec390811b24021bf4391801105da43e46218fcd108e15fc15381e6988712d4b0e4011801a169c8e54005801a169c85680e300020a7c09582d3191e310c1168f3b1c52052408f86fd0e46365417690f919ee079c00280109b2b04ac0d14c43a15a) (ReplayFast.packedGroup 6 0x19a436284dd1c4a459c26f84dd0a8a063c09581df080a182c340865b06961acc35783530c1a01b405b80b30cbe18d41748c53092e3c1c1b6821308ae16f232fcf0508ce137420281df05a6205c17c863700b6144423d82b5085a071c81394930cbe3d5c96288468cbf052408f86f70f0245a48ad91552d6a440a306d6db0172022493c88e12295182e26f80a28b5b19a418a45458096039404444a3922a35ca18ac12b033a025c18a4467aa9239d221fc04b1b750c5609582fd249618d4164849703e24f3c1c48e1b187108de008800102560b4cae494d32b0a11f423b867306260c5409c8237068a0bb4251819b319e04ac16980010022534c23e95850ce619b4189831508ee04e411b834505da0d2c251819b0c5a1264ae481df087e15142d3854505a6119c2d680d70292047c37b86ef0dfa182c8b78f8d1bee433473b843703525bc48ae842d294d182e28c8f8f219e5a748ba45ad87a63bd4234841b1de1151682c8e531b923b4c7ab905f25760f2406c8846887f0b4c09580010022534c23e95850ce60c4c18a8477027208dc17684a305625e8415c826b01ae31bc21f8f11023e1bf4852929b1ec65a7481a443f829210fc08f86f70dfa1bbc2a28ea51f8e06a4752894d1c41151628c8fc92d3a43d2251c49909465d8c2a2846700663e2c0228fdd12a61bf42d392d71ca6417c95d954925c5169e8b1851922c9119e2338ed28a8f0f246c3454580960394175838b0111116e22d90d48a7f08e411f82f88a7704ac3c3924a846f534c31a812b0932068c0ce82fb0516025c11b44a387a632f221bc11f117a1bf2213c1a91f090f2e06f80db1b350d4e3c28d72846f08dc040838b18710a2e095801f00da555c13fd3cf187108de23d8089056a02dc0f5839283873c3c7ca8dff1f86023473f40c7880255fa008c01100020c242bb80c706c1032628c91768023000400881b30aee0d94063c76f000b1eec0024011818e137c332812b080a00041698011043608dc67a8241059644c48308f0f221204e40a7811f1f2a02c637f82ff086d00461e580c709be19941ee812b080a0004169858f0aa6004424b863508fa0be4a7691ef038602c4158913120c23c3c884814f023e088437b86e304120bfc09c8f948163031c26f83dd079604ac00884970c6a0be4a76801f0112072401291ef08f211f42c7865f299a10142fd857506e2032414b97690161004606383dd0796163c2a984df0cca0044095840503be00041698489084e0b2c16482e9027209fc10882b1221244c48308f0f21aa3e541109575029e047c141c6f90e5109fe09584050002077c06384df0912109c165813900220b2415d862f07ba0f2c2c7865f0cca13441a594cd0aee17ec6af808906a61afc9d2827f1b7a177cb678213051509fe6af85fb06ea09fc0778283033615d40b484f3072a0dac2e18c4b0a7e15142a385a7063e1d843af93e70f764e7429d86070c26183c2cf859d09464bec5fe45a796be1ddc5d94547942e27c450889df063e11bc32587a08a8b1f8450e8bc5171606eca31453f99c614fc2a2831f294664043af86130c1e4e2c5fc4545975a1ddc5ac453f94264eac4f5435386aa4544bd080e901de066c1a995e318b6312cc368516884f1994adc82f91a525da4bd084268797031c32f86650256101400085850b1a0f2c158853507ba077c1698d2922623c3c0a5811f0dfa1c8c3bd853f092e456431a88ad2876458229fcd290a6a0b4c2a3805b21aa35b422dd69922110f2e2c685850a6a031c32f866507ba5334095840503be000416983cb092e18b431a847b08fa11e4a1d82f90a8a14fca3385ff2da64a7c88f819b2ed2169c7ff90611f2a069422d453f8a2646b47a4920923ee052c7ef445b809a013c03682b922623c3c8848c791f290f2e2c680c709be1994a66812b080a077c00083890a860e442a382f90c5e116c2ff8e1d03365cac1e58c5288b7151c17c858d05920f2c6298e6701660d540cd8c4b0a2647b21e5c06d05723bd48b540c780220d2ca66812b080a15dc0ef80012b92534c24c95850ce218b431a847b06ea0f5c67a82f903aa151cb5d94ed23de163c0e480c703661b142fb8575294e4b442e1841b0796182c22d85ad0a7e1f543bf87390ff2181c2cf85e904c62902305cce30fc2182c12582630e621cdc944881b2c4a1854af3460b95ca2edc280934687971b140ea97a90d66600c14383cb08b61dc4303859f0b5a14fc3e587d525121ce418e8263058229aa2d6cab10eb62e2a22dcbc513e214fcbe58c968797338c3f083cb0496098c39887372512206c72643cb976e14048b940c78256534c31a82f90932151ca7681c9004a0f5c67a858f08f65aec23e862d2b0a19c4ae48011069653340ef86c50bee5ed4058c1830335004609582fd249618d416484970a8e53b2002c60d0b22182a000c0c70022000433595c9062a090c00298a502560b4ca698499080a11f41eb845b02720f2ca1e8e0911425abc07a94a908a614047168eb31e8a55fca9580b088a70a9c1528a3887970044000866b29a60c5409580c70932116c23d86352b9219841218309000a629414f83cb2d760bec1a281b308a60a9c1b189a9151a29f4554876909fe01da229c5c7054e0d8c3b586d12ffe1a421e5c12b09320f5ca69847d0c6a0e442c785fb1abe2284b5780f5259e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d408dd57f0dd21bec0598f04810f196c61a8e751e0a0b2424b865b080a0b4c05986f70dde02e481396c1010e1abc2de8c5508ad02e6108821504d64adc18a956a810f3fdc04381ab1f21021e37b86ef0172021cb6040bf9cfe55946ff40b98dfa00c406c80a28167043c08f814b1f01028e7c581410c150276041807f03820022043c0d92d1e5bc4135842d04320dc495b400d80120654008800d0e1e3fa2006c00901da0654095800d010e5f5462180b905f6006c31a8e16810f002400698d3002200048b580ed032a04ac362864d010e534c24c86730c6a058c04e838f0716569caab409d81125b6c00f80b9279e555a043c0ed02ca19a426e96af05fa5b6c00f80b9279e07c2006c00901da061c0ca800102560b4c04380710a7618d408d84972ea214d40f682fd046a08fc10e901f1e1e03fc08e86fd0e46116a004c011025608dc05980090346066c1a5800d013a02fc0f480a2851b11041b841e98256066cba081a3043601fc043801100020b4c23593c1080211040f491611bfe41847878c3122f907a61a586c50cb61a042a24115a0ae037c6fa40a3802202cc095800903460d2c006819b013a02fc11b800122d60d2c05f80710256077c3628669207e028c31a82cb05920ba461d8c53092e0914783836d06d6177c95b82190bfe0a3205fc0710256077c15882390a7e18bc31a82cb1876314c24b8f0706da177c144400d801208dc05f80b3022a04ac0d1819b000200342334115801204ac0cd80bf021602cc008823f1c5e14fa05fc009016608dc00080bf03d2045403f808708d64f042008e7f1bfe41847ca842d153d04560598009017e04ac0cd82b1022a14fa118cbcd25150456317807f00e2021c23593c10c0204520f4c12b03460d2c0cd807f00e2021c00881df00025aac36286692782101432d86810bfa045429f82f90c6e08c40f497cd056a218c3598660861b0f2c72980d91b91045631a8f26817f04ac0598237000202fc041807f00e2021c8b5853f0c5201d205fc12b0012068c1a58237002200043628669017e16b482b40bf825600240d1834b0d8a08dc32d82b104d602fc3598f2300120b4c84381bb0d7d02fe135812b03be1a04004819b0226068c1a280b300e20b4c21b81831e6e022c3c38095812a375406c8e5a812b037c06d8da0801302cc041812b0012025405f81152b76130c24b4115817e04ac0598009087e14fc11b800122d6003418640bf825602cc004843f05d60254186818f00e202fc0f4831305f102fe15a8497022a3d32051c12b00e219a481f865b05f218dc0f482b4801b0d2c041812b03be1b1420280a280130004059830d031e003405f916b0626002205fc0b3061a0d2c0438237002202fc36286691c4902fe000800d01660c341a580170d8900360598087046e020c03f8071025614fc314800d00e902667f28e6103563db2006c0b3046601fc038812b0a7e046c05c80990562004411c80870c6a125cba8854d0b520a74045826b061a0d2c169800d0d8a1acc32f90a90292047c37b86ef037606fc05f8ea88cbf04ac79b430d80fe01c4095853b023630e2059c23702560004059819b061a197c3c2979922d51e16bd0974122f5197e025812b03460d2c00086690d8a137c26e8015011203a482b812b000200440cd840509ba5acc26f80150096022407485ad8b5a1acc8b3460ba2d231ac8ad45ada29e3e143059128861b04ac0598001061a16b43c2916b056242b479d826b05a60a2c32f4785816608dc09590890335197e0a4811f0dee1bbc53c45ad861a02cc11b97a1025600040cd84670b5a418400082d30292047c37b86fd0dde1bac73f8dff1f2a036c046957f03521004060842d08c116b609580011e1d119eb5e917a861b04ac05981a3068a0d2c0cd82370022000416986690d8a101426f84dd2a4216b43c280f908ce0224035867d0cbe0c34785465f8d66197c82b47858b5a04ac059819b03460d2c11b840509be077c36286810cb6044ca90834505a60ac415c826b00da035c3c28f37086e060c0458787a152052408f86f70dde3aa447280be8f0b09ac3598f23210e0b4c3bbc6bf0ee33a640d48fb28d7f052408f86f70dde3a644a68e148b5b04ac00880b30336068c1a582370cd2101426f86c52a4213741a2800105a65e847a7873f0b5a198435986bf01ae0c3682e830d0e733e44394c1a91cf50c360a4811f0dee1c0c37e80331f224fdc8bc912d0e420c3463547218dfa1bac37b86ef1bf6347473d808d1f8655fc4a696f104921fb235fd6ab0ad61f342344661a0a6197e7c2914f224a182e1178d971bdd16b63628f010d663c2a2a2c09d00960d1409581df0226060c21bc4790fb613d218ac42d06e10a2e75581a91f9903960a781431d7d02ce11b801100021f5c059828b01ca059c00a916a81cb004414582eb279e10fc000823701661f5c09582f903e207248b580e503be59741ec955108d2125c31696ac85170004008823701661f5c09582d3062a059c14582ed22d603c42b590611e1e45f473f90d522c2052406d8436851708dc18a81670002004405987d722d6384407883d90c6a0a2c04443158002004411b80b30fae0c540c7916b001308dc00880010256597407883d9092e11ac31a8401279e0be48f790611e1e45f48ac8fff1cfe409c1e380db001102ce3eb85ad0696) (ReplayFast.packedGroup 6 0x46c8c1436d8d025da411c81e908b6122c0d1836d033509fe04386c309be196c26e84d70cca1a04000827f0916123c091841908ce03dc2348709087e17f4c6585ab0b6218dc1588095033e0a7626c834f053a540a26ccab30305025607b809488cf29942a7814f08ce3dcc87a8de521d643dc02280df078e08bc256d5f70db1119e21281230d02000423382332cde18dc25681cf009e0634158834d0bbe4d5c9ac8c09179a1442233c467095b4724113814f1f5201148e28e0f237a037c2564467884a00040c68466895b10241a9446785620d342ef93572a520d3c319935924ae3ecc8f1814f222238548ec82ff038a037c36d44198cca09fc247854f0246122c04386c30cb6137400081970a76438c0778681056217fc7d48d4b2392250c2008045044e053c0df91bd06a700d429c83c72cbd09fe043814f0d86137c32d84dd09ae1994340800103be09fc0d1819b02260d4c24b854f0c6a11ec23c842108323dcc7778de521d643dc02280fd01be0f1c11786de884303dc384843f0b62074cbd0834d00e205e40174419884a066c0d1868100020ac42ef834d04d60cc419595030a22114479182d70eed0d4e32d81df0d0209fc0cd81a30d8600041c7402b80560e4a13fc6c309be137400080ef087e046c0ce80970fae01c413f84970c6a0a0615a81d304a60ac213fc66501de0004361811b04fe137432d819d03be1a0408984892ea2106421082b10bfe12b208dc28106a5021e36184df0cb619a426e86650d02000408d84d90916123c22d853f08ce021a29fd06b01ee10fc8318095831a151a043c00109b2046c26f84dd010e3d8c07b843f0b5a3d6a043c48f00021a04332865b0916116c532854f0d86137c26e8045028a0254be685ad033e021c81a8dc7207640c407b8469078e10b42fe82b104d6078429f8e5083c322a4377956a810f078444a8401056209ac83b907f0a720f1c1c0877d0e5a021c82045ad80021a04332865b0916123c22d854f0d8613740c685bd0b5a40d204ac04f046607a44b780951cb6429c84a92c51baa182e36e808d0dd25b5a2ded7cd03c216b607b854683c30784855454788d21c242fe85b105620d349ab834f053b111414e41e1a14e42549628dd5084a412429c840907022cb45ee8be10efa0b642f187252e2e078226cc00102361b0c26f84dd0346066c26c823903d20db226cc4dd0a8e199423384d88a8f19a46e5906b1eb23b5444a80f708d2043c20085fd0dfa1bacabf8e550a7f3104ba093ba89b3077c36184df0cb6137426b86650a7e125c2a7847b09b2013c119843f12de035c76f8545a58a211c7b144d9af9a524c26c453f8d020e3a08dc4df0cb61374332868101de5da421f97cd0236122c091819720f214ee077889508d2105c05a841f0bfa0ac43eb8071179612b6340863726b263042e0411b89ba137c077843f0cca19a408d865b09ae12b424b854f0c6a50ec26c906b1eb23b548339069112a081407e853e89b313647b58ebb1ea63d7c7aa8f610a720b5c2aa8b4489b3051426c853b1d9e40d481980fd112a14fe20095aa8a7714ec7728ed11dba14e417f8555170d14ee0a282d7021e1bf437f877b0eb20c4482590470a7222b226ccedb213240c4822909305ae0bfc2aa8b14895b5b04b2e909d1ec63b7c83590ab206a41241e1810f108e0b5c17f84ad0dfd130e02480471ef5128e0d48d9f0d66368a233c227045e40ea22dd559047261440f74237808a08da21fc04f0466022221bc539138d0f2e16b902c8503077c340818f05620bac1a685ff050254a4bda9402871f016c197834c86db08e40f782b1069a5ae412985ff06560a720f8c32b0699046e10d811b03e10d4e15887d7069a17fc1198255069e0a72189c3131fe50c5673f8fff03563e52189c1ab1f090bf626c86e885f35bc4aa38dc4816702cc6fa42eda0c239fc0d48f9485d33a7c84881a91f750b262a696ce846f010c71e421d806659f210ac6290ce108160a5814902823d620f8d0231fdd07b61a986b309450276782916922aa44a404e8f8a83cf39846ee808d03cd07a60258d60812b035c04a804b0111047e10d90270237013c04440b9a2d20f1c8aa40a38bfe447a04ec22f2145021e0e28204801b18a433740098376397a000c08700120004073800c810f00240b296f70001004690f83c32401000600480012ba603d4006c01125423ee2000c009013a634c00680010256021c0d080a329a618d492582fb1bea3c14000916b0002058ca698477322639d40e0808105a6000408f86fd0dd61bdc37794d308ee11ec095958509320044abf8401072624a40f586c501725b048b48f8b22c6151c8ad40a380120594095800d010e06849e880a28167036473a40a38002002404e98d322d600240b281c101ae02040958001001a0274c698df50cd23c140438009013a634c00680011cea00c4095800931a6004400082d305fa492c059811b0c520b2437b86fd131607c437789290d8a101405c96c1204e028a043c009001a0274c69808729a611dc316812b2b0a00440ef800105a636247dc82ed2542035c78281e9023f043c08f814d1f1907a637e8f8b22d2458cb4e90ca810f05940c4834b0022000409581c1010201b46fa808722d619a4749408786960044000812b010e45aa08ec1ab1f15021e16986690d8a40fc04384891316)) (q (ReplayFast.packedGroup 6 0x408d811f000608141e38f9303da063404b41ed9bfa067c7fe81ed069908166f88f87226a06341a68ff503db0c640478101034a2204ab1817080071a0408f814f040a00dcb9c883d0dd2000ca4d800f03da02b40c68dec8007011400180ad1b6d07b61b3800f015a37cc02896f303da0eca102cf87008a08140c69134823f41547ab905f198e01140a283530c6e2a4c8144015884a1a0406b8061061a11a431b80150876111c2228441256e2a4c12281cf10ee086205cc03b002e021c33484dd0cca000408f80b9045337ac82791271f0244bc8958031008a050c1e395f704521b6205cc4dd010e005c08f81f10246122c01d865b0cd21994000811b01721184b55842d00da03ac140814f03da0634146838f087a44d41e38dfd22ea39f478f9718851b053c1468db71f1e3e1c71f80312bee010c36c428d829e011489a80370d9a1b643778ded2bee39e40d496f083db17f421686c30d02067c61981ed0c6e0be4146838f087a09fc9dd42f99b6e3e3c7c397191c7d0a36022828d006e1b3436c86ef05f239e4afb8d9a851b01146f88ff51ce65adc37788a88503372482a8f5720be416c11b8e53006205141e3860a8173262c82b814f01720a34140818d226a00dcb9c949b0dd2003c0568dec851b01147c54281829e262c10280372e72526c374800f015a37d2102cdf111723fd20f8c03b002e021c361866909ba135c3328001040a100421281a3033607c4140904f1dfa3e04897828d045308a41e5428182360a040a784191e1a3af47848dab1e06011401883c709591066019828d1b6e3e4c7c38963078e5ce436c82998dd25682146c49708f2211c1c78371051a10f42fe841927760cac39f41f1884a035c1868469088e11140f893ba840b00ec00b80870cd213743328001023e0a6477e91271f0244bc102810f078e011437e88470e560f2e14e90c2853313740438017023e00ec361865b0cd21994000811b03360a040a7809d08c25aac03f80eb05320f2a20cc10f108e0e3c1ca843d0e521c821e5ceff1f06211c04b83c722690a662fe809d069a0cc419596a7053210f495b82171e0200cc1c788471b6e3e3c7c38f8909861024b63438f871e455c1df915e871f0f1c1e1915285033b4c82a8f572146417a13fc3270699047e06b846b0229046e14e82808077005c361865b0d0200041ba848f0235005e043865b0cd2137433286810002005c245848f0246065c08f827f0076460c6b493cf230234b415386370fc24614549853921ad00ee0008f81224e44bc6878045028618dc8948d6908024f3c54990c3045200ea13fc66509ba19a432d8087002e122c2478123032e047c1ae827e86db2a4c0fa85330c6d09fe33284dd0cd2196c04380170916123c0918197023e000413f86811a2644e431b8d69279e2a4a14ec21b2c86409a13fc097218a0a040a79135037e09fc2008d6922710a06113822f21a509fe1a980451f05047e96c90630d020004828907901e211ac20093cf016a047c3458a93179618da08fd07f20ee0aac81683c7006e14e47ad8381008a0514a4b4017810e1b0c26f866909ba1994340828104fe005c072811f1e2a3bf478c8ebf18fa3c4c07880e3045a011424b846b08020d4c7a38eea823f0d743408f051e1a3af47818c7b01e208bc022849708d610047a38ee9007706fc1a94017840a005c01d80e3023e03c423485fd08d602d42008681092e077c7a38feb06da460414e822d044a437a14ec0e3107a0a748cc92b123550a7607183c7108e3e5a08fd1911f3a46841e3822d108d00ee3408f81224e44a48978d0f021e0f1c07886fd092e11ac3bd840107023d1c01d401780020d741028681092e077c00b80f108d611a420093cf016a107c2fe8f471fd60f2c14e819d023e025c1c790c5226a010c1a9429d831e0d3414e8c45065201c4213860c879717f4078868101b60a740ce838fa26639bc3ce945e853b063c1a68c450096398c0f68e7d1ce60b5c21b427f8502021c334866525b209fc8278ed520e20aac747427f8502021c361866909ba1994340849703be09fc7698edf01e211ac23480b50bfa3fac1b68ed684ff0a7496c8681092e077c155827f1e8e151213fc4790d02000413f80f108d611a405a85fd1fd60db41e582a714ae293c280907a86db18d4000818f069a54a47048c44853b1a0482b8f5720be2084663905508d6043c1e38401092e1bf47a3877b205214e41c04281810e1b0c32d86690d020dd4b2e800b00b6339cb2e8001053a0a041a6832706ba452214ed079069a0c9c843428186ba44e200bc35d002d09fe82b92d91ec63b7c855903505ae5cd437e82ab054e1c8c8128562812f5f4c8a040958a9a0d342d485af0b6222141938fd93079021e36184df0cb619a426e86650d020004043836d04fe025c140848b091e048c04a819f230603dc2348709087e17f4c6585ab0b6218dc14e82b0812b06341c780f7087e02521c7cf9d2342464486e8e07233a400c0228143078e08a406f840911710a0604b866509ba196c26f86c306da19a43408281071e066c24b81df022618d423d842103450e3e7ce8f152342464486e87651c0d0a0634083750237002c0d1838f0335025e26e865b09be1b0c1b686690832025c2458123032e14ec8c14097823603bc21f8497033a18d404b87d700e20a0220cc48f2cba) (q (ReplayFast.packedGroup 6 0xc0b281c101ce03d403f939f0cb61374332809500020b2417c8015018a1acc0fb83b687ef125c0d081df2806447c622833a85f305940e080e700da1a0417c848b31ca18dc0008165038201fca5880f501da4e7c02b432d8bfe0a5a17cc165038203d424b847906590b2600181650382039c07a807f0cb61374332868100020dd42448c5d001618dca5882f90bfa115c44283ef05910be600181650cca1a0432d848906ea002c31b81c100020254076848f034203d417c833530ce0cb628891c685f305949cf86810cb612241ba800b0c6e070403f8d6d2962044c07380f509b20be42e786b323650be62448375001618dc16881d109ba08dc2a685a9052e0d448d9429d979a115a08ed0c522460b5c77f409589ae0254c6585fd000605940e080e701ea035c036807f0102064c0ef939f031206541c781b30d02134400086650cb6358c1a6829d00b6047416782cd065a0fbc1c290be853b500c04e80c52a5236bca1e84530c7214046178ea71e6a388c80d8fc901223f0a08ec05b059e0b3419694b1179a029c10c8f07005d0256332809481c33fdc08e8e7481730a9c1528a2c812b135c00181650382039c07a80d700fe02040c981df273e06240ca838f0002196c6b183f7069a4adc14e80e1256e0d34a5880950171038634084d100b6205ca94809d054a106205cc32728061fc405c83751162038214ed2b7069a077c340829d279e07c417c94b10c6e016c40b952908da02742298a352be650f217cc6810a9e025402d429d83ee0be414e82a70fc236c42bc830b14cd10665658ac715861e5c56243f783260dc21e5c36d2dba33321dbd133177236ba08fc30b22fd038658c8b1301c22c52059c48b0246047a04ec0b3013908de244823681c315e467140579c1e472487191bd238a44e40708056871f000c26b953c800719a40014373805e0ad41b941b7b0421822001c003036e12cc0aa8003036e1aac1c784b302b604e423e8496871f1a041ba800b2b6619946454381a10e45241ae918885fb460c78e82d721c50be68d090f705ae3ce214ecf0522520b5c86541f18b8e172cbee41b78006056c34084d70cb606dc9dd85b32b6906de0f884d70006056c4bf81b7027107c632d84d70006056c3408375001656d208ac11503e10a660248d5c851b3fcc0d28f84850301240228fc0848b4f04bd04237810e0e4a114c5090305015e204805684330dd400596cf295d08161a782b0822b038c08a41f1822a03846ea41ed806600d40188da883c3009cbe141b5869249fc0d1819f0b56122c19a8636823f5f3495a92a481cb334cc7687e0818b152c2a7811f110902e68c48fb305fe4442055c4ff0a0a285a050c0870769025e2d89516810f14c4a04403b854a60d200bc1cf005d00562fe845908aa0fdc1db400f8d021ab419386368007000433284d709ba19a432d8087002e00ec00180150172025c007835d014202ac1e38de9231902ae9e784010d0202ac0628fa31f3e326c02b81b51ede0524072848b152618da062c04502863eba055c0371b72382c022814306a6526c41e8de106ce078470240a1a79e10048c98e031f3603140a180451172211c8008f13031a4602007d3cf08020054340800f20ce33246e590711d1e3b54245863700ae2a4c8154057878e14e417e80a0801f4f3c20080150d0202ac00783c72556015a007c00f192636d47b381b51aca122c31b81ed0ef21ba40508a931ea507b67b5838106f614e41b383691ea63d840f0d2df292506d6b9c82990235003e01b8045028a20f4a4d97390db20d9c00786e90e4e02b41c08ddb1ba614e4a4992df1b8d02ae2008f5f213202ac062c57f1b5d02ae0a280451f5e374204bc0010cca19a4043803b000602e426e8017002a025c05540b9845a0894115829d21bd025e3348665012e03141e381b52d5603ac1ae8e0b1f4602e474441b586ba468208fc1ef005a071ca4940c5818a0d747cd40c5823e5aac075835d1c063a0405cc1a9054e0a942b44097817203140f096ab08c203ac21681ed06ba390402180971f3e06d4b8c41ed86ba36e20f0c35d1f39031601b804502860784b55846101d610b4062811b012e0d7474240c58286011436e86f309460d7415280c51b3907860a1804503c2046c1ae919c83c30d7470340b9817207847cd814f1f7a5aac23080eb085a3914021809683c301140a1811f2d561184075842d012e0d74740411f86ba464205cc35d1c0502ae26e80170076000c00a80870cd2199496c80ab01724b1496583c708c210f485c40b98002199433480170076000c26e8015010e4b64055865b0d0202e408f8c931eb23dac7b196ab08c201fc075842d046e38f404680971aca122c31b8f6708125b5c3748779070214d429c837f1ea5047e96c811f028a41acb55846120da03ac2168e552e323e843599064823f011408d90a72d561184075842d012e397208dc0370dba1ba420496d7001e526a05cc0ab006e372c6ed8db521f601140a28dd51b4e1b74b5584610de603ac2168d992d6e370c0c68dcc815737447af9067008a051484a96ab08c203ac2168e59012e4b2c21e9096812f023401886dd03c21ba415180aa802b035c07180dd01c236646ea8469088a3762001c03b002e021c26f865b0cd2137426b8665000207c424580b9279e00541148425279e100409186c30d02) (ReplayFast.packedGroup 6 0x33e401c41118a8a028c001864d00ea0cac000834d282a0ca4b5540a380ea028c0018c8c81f3044408e40a3814607cc03a8003000202c407c9415112d03e6340807501f207cc05180b100020f7432681e109e2125c11b81f300ea028c05880010346000ca2c834c83c3028c32680f900ea1a040ef811303e602c400086b90cd615dcb5e80030a22633c19681e1223e161444295fd08ca08141688fab2ee20be458681bb04fd0be61858b6730be2d4a168cfab2ee229241858a5c81630cac0d140a383e6193434080a301c20be4a3692cf0161047600084d8816301d419a864d01f21a040ef811309be4e7c6b186b90cd60f74b5e80032df25bd403f95a30312000495a837f0aea0a5c1b8850b0162122490c40b19dfe448c08e8f83220243141139735029602c2051c07503be358c07c83dd0c9a000c34083b70b0a0b440009411046e500c40b85df01450ede32680750d0207cc0ef811309be4e7c35c800305a25044b7c96f500fe00041968467102d0cb61db851085a301d40f984df273e0b440c4832c876f078488f87d311090cb68e284c322710b4632681df102e0a2e19a835083e7193400198590d7a16a49d080750a1607cc1fa83b683e706248d940f980ea000c64680f882130a2c85640f981f20cb40d140f98006193433784df0a8a0cb403a8681065600040ef811301f2142c40b96d5256a0d44a4482d128d210ea07cc64d09be4e0435c8511319e21ac0f0818308ae0094a4987d3021203e40f94545865a068c001864d0cde01d4c2c86bd0b66205c2d493a105c70cbc171834c876f000444b432d8006193400096f5065301fca0d427fa0e63db417f904c81c30fcc809407581c249e4001864d30b2137413f80b7016a000428885fd282a1a046618075087a1114194819d0916048c0aa832d0a8a564431b81d106660b42196d4150c9a49e43408d5923a6564431b81d111c210da194c197069a077c194959080eb038413f80030002505403a968528220d348e54097869a436a03ac0e124f21444326827f016e000c66184df09ba00041f785fd282a1a041db84572706014403a80990a8e0674247848b0246025c31b854f28224ad4196454f807645aa2a3c34d22d6504401d427f8002038493c851100065054340864d30b2151c247848b084a110431b845f04fd152e4c3899313522664bb6899484ff330c13f819e8a8f066c0d096f508be09fc17c4545b206313229fc0e31b8114ee33590da88b70bfc8c74287a01e3a640d58fb281c303842858003050d038600180e123a6137407080030d36116c0cf819d000605546b48d2f0155116e070845a895b24ec27f896c88c713fc554445b80061a6c05596f92dea03d49c181e686df2bd42808af0850f038414342e580e20ada143c4612395079e755901f03563f320cac92d204103be666854f05ca08eca5840e181c2123c001864d032a058434084dd244e079c6b193a101de16a42d586bd020e00041588139050e522404c82059f56468c4df830b13a1079e24584dd091e19340b086810256048c22d81e70a165bec30188170b5e16d42a886bd064e522495a866f06de4f520f3c12b0c9a6164102834c832b038432680030d02079c1ec84632d56118403f848b0bfa10f40ca93a128b216ac083863700020d24b6a92b531b219ba0cac64d00061184bdb985909165aac036868102565eb40ca42ef85de19ba0f3c0e1091e05540018193032e34bc8b582a71f56266a077c0ef11f201d204cc09903ce393c0d48f5081c3193400184df000203849cf94890cde5f440cd4459847a52c20f3c1a7034a392a055c0ab13fe14044fc40e181c20bacb7c819a81c3193400181e709ba1a0422c80e0832b09fc31b40e1a706193400197b730b210b426e80e1033635a490c84dd033635a4000864d00065edc2fe8681032a12b41a693a128b216c44428213280650ec26182970ace32aa261c45309fe389a256d32b069212220cac4dd033635a48b540e18002193434081b31ac60654b7a81f1069a03d4995832700b603842568815287912b66fc8f8f1ff239e44c5953481c312246fa80e11316559473a44a3894654e222cc6330c620edc2358d69313a01b4337961d1869079e00185110d2e19340008fd903be16d440b827f0d79070e0f381c281f303e422c8b9b0cdd128e495902083cf079c1ae8dac891350f4280845284c3098481a447b87de4fca233c2d11ada094c14b43f582fa1442053c3f5014d1166551829101f1111e99a84fc888316ac2dc84288877094c196443787e23d341b942f983be0be2213d6f503450a66022829888435e140f044199f2206947fd41e9848207a21fbc1bd10790edeb328dbe871f276c2bc89d885fb0f3c1dc42f980b61092164d5e3092d07262928527182d03161209798813b07240fa40958bca2fca001c66909ae000a00ad6df2db6060a001c00302ca199400a97cd038201fc04a8681013a122c0c280af039e0314bdd8210818b199400a97cd0d02027424580af039e0004c12409d8002000c0b28665002a5f34b5c92b70bee14bc0e080ed01ce03d4036939f1ac6196c26e8095071e1a040d0837131960314212854f0bbe447c1fb834f013a0bf405c40c5802a000c0b28665256e13741b883ad0cb614bc3408095038203b40d0811300025f34036805b039e00bc0bc8ab2802b)))) (q (q (ReplayFast.packedGroup 6 0x6de0db851e958b0c2cbe34ac3a3f612747e44ab788c21ca22d0c6b9280d0a8e15185508b1711bc2d0438d8b160e32558c2a115392ab62378a9f8c9623fa549c5fb2e85099e2e582a30492099a3f6c24b049a28fa129c2530fd9162610685891d2129e60ac95b494cb1d84a034a378bb628da51ec52908e2201a3e3c7c70c0928de1c8979690e717244394a35a8261a342ea87e0938f193cafc42af84aa0aba4d1d65b269909661c88c3e83a7096416681d292ff18d44bf498b834e55924c3c49718ea3b824bfcc45068525ce093812b062d25c662384fa92db33ecae8496bb156124a4a1d8f919f63edc235493b847607ba17dc6332d1a0bea496c08500fa11a2120d7a131e20904339492b9d363ed40d59010922b023c0488da484af095c053480bad72202a454c8a922e50f5e1eb8aa28af7006c00f825d0af51bd618686f52d6d24467628e3691f30ad46c7802e91cb106ca2848bd85be22e6947868c916b488c7ea849d240d22a68b6851920b9118ebff84631a8522863138490912f14646ea45a78b4e415a443c3f307f2118243bcc9108c1196632c863690d711e42494863910e2e8a41cd88114d520868ee91df0a32421a405cde3052d1fc62bb880a88570f0c8fc43b7876e10aa3f6c20f052d1f6e32187d7901e491a3c3d89312c11cae39587868e4b1c9490a47d588de33123d7c4451bce0a5a395cc4f0e551eb627f83e3288a0e9c3db85e510561e863f38b5c8f3b29bc5ce8b1d2f022d4a3cbc67d12d51d963b291c48f0f144c384c70923a11cae1aa90750e5646da3c2c63b0a751ca639492188ef717ac2ea955a8eef49cc3688e4c8ecb41e428c91c28e7f11e439cc2f109ed1cae28c91b48e5324448564725a1521464907472383763452390c12309251c3e3db84ec8e1341f428c91cc86a7002c1a9883d19e11bee005840918791b9e3af87470ec24f9c0ee9265315a0b7a1b7cfc51fb615547bf4097812e0dba36fc5d504964d6a36dc00b078e0efc6bc46bf8c821dac92146b9a72a5c32350c04b00a21152345c3e324b5198697e8cb88cbf06ec446935080f7140403d46578ba634d2318c6910d121a3a2b7c5010c6101eebab8cb90ade209427286d100f518c699093230d1d18be1858ce08c5b209465c40c38ba2030a306c81b10725de2305cd0d12e116f6abf9573129916ce0b2939e8b5b178c5b945698b8e4c3c4904563a16a3f4c0d48eb08aa3171c98689208a9f50bc348454b8bca178c51245238a461a42189c3131ce1151e07596aa8a8b1b9c44044d98202136229fceb7217509866ea826120ad14ee2f2897289e7173467144f18b96325226cc1431169130e2e398988087010c4544135828204d224bc1491d85121e4a58c66881f1724207403f87b200fa233c635187510ee32b8c5e884f1a0c2434419a09a3dfc0d48e6c87eb2ab418f43b7847a074a1bfc7af22a10cb62b38c7286531a14a80430d8122335217cd41506990bc6289851705db0fe4b7d42d180a200bc15a836b092d09fe15282a7146d08de91b82ea840b268cb7d401780a25afc1d6801683e74c2c30441e18b8a172c3f041c387de560c64f8424823b047485b418181d6517a08ecddd0812426a088c0f5276d03e675a90b8807300e4001871c81df171c986962481af1ce482e40b38a7e0c3203ac149029e3c6a02dc41920b900e603a805b03161a04001807500b6193401c848f09161104ab886370d7a0cd4059850b01f102ce01c805b091e01d4001818d084a061426e96470a7601d402d8039091e109426e96472e82193400195710d7a038421485b10d0211042458637020a0cd409592b5052e4f04a5885db0b8606340c280d72d7a02cc4c3854b0fc203bc2bc8fe7255503be1808a53147a5db455b403980ea016c0c5803881af063434d403980b601d4001818d09ba00e491391ca80af61d4840403980b601d40c280390006063429d403980b604ac001864d00b619bc0b0948900b601d4001864d0cde1a04247848b01de035c02b86b9031a1a6c2ef81110a1600e431b8335223d044602d80750d72000c32681050d02118428883f51b0a205cc6084f281af0bc4b194057800601d402d864d0cde0634340848f091603bc35e85b30bfa17fc31b96c30562118402b40bf9bc61702051c4970d4208da02dc07500b6000c05183d92b2e142c32685fd0d7a1a040ef8d69083e564419b911e8163036c06f8da4812f141427f8afe80b7044405183d90c9a01d40018681023a1ae404b805b09e2142c24b846108d24f040ef8371083601b4c6c8181233613ca02dc00300ea193405183d9022219acba096bd0d02144421680b1282203e400081df03c2016c0c4834d282a328c91380d7017e0bb415381c2817f070c1539159017e45dc0dac4091bfd02c605180030c9a0f64088811d0162358c1a88681036902c628880a3016200041a681e1ae4a109a058c097000601d432680a307b2044408e86b90d020cac19b843903be17040f985de812f028c03a809709e2142cae08460812f028c088864d00ea000c1ec811d0a2210e4a2c858d2f421a0435c866b09be0f640588015000203d404b40b18a5a0cdc2e085db194603d4058411da74a616435e850b08c211a4ab883912b45044600180a3022204740f081f388be109a0f0d3a90345047632696ab00fe0004a0d40399a26) (ReplayFast.packedGroup 6 0x2c543b4963083eb0a9c34281f5023e0d041a48a5d0882209c3a785370dcf000452445378ca21914a8d812d08ee151cb8884d7159a377a1a0c2a7151a00045248dcf1026493c22041f589360a9c98888250da2001c0008a8d1b9e2922003c7d70bb2047c3ce846f0c861b9c98288270cf2001c4fd8001137e23fc4e84007823e1b9c3219305104e1e743eb869f000e1e5c28985d90b6211bc41686d510561c6441487bb069206ec0fa81690eba239452e41f58e9e047c32186792b5a52441a081f5057661c44079527025e29245968ca71eea125429b8806901f2c344348b668faf1a74003479d800e047c37387970c864c14413874f00022d944fc952716551e5e4b8923a8dcf001c08f8643248e209c41587190dce2cbc1a3816913fa06ec3ae8b688dcf24dc6308bd908de190c33c88d917be23fc5b440078f3a001c08f8643248e20949398a8b278e2da2003c79d0002001c08f8b2f0c864c1441487bb1492185e2f29838800f047c32185810c2e4c14003882530b628ca30bc6430fae2a2a003c11f0c861b9c3cb85e5260a001c412816924e65d7c68f82470b4a185c54287b11335185e2ec847909f616ac2da8a8114a2185c544479797be1f8440793048dcf0afc08f86430b461e5c236846f0dce2a2c4fb8a848dcf18f415f86e72ebd27de08f86430d3e1794003895f82d21cfa3cec79d00022e72449c13d021a224a497c88d0c82204c4129276823f24bc08f8bd513ee2ca40dd8b631cae2f4a08fcb29023e2f5c5e98a832f022d8a351c5e5054e172c351411f92be2bbc08f8b9715060afc4fb81bb2bce4a243b48a78823f0d241a7811e8d4f5d7c2f29395105a1a9a53cd7c917a525ee5d1925111c9257e4bd8bd512be2f4c2f482a5130f18ec077497b84d62f4c57782a50d86358c4fb81bb056241824b8c3492e1d047e4978b2917a62a0c1539133245a2d8ca44811e92bf2ca4497c00117a5244666093c691cb06ecbe445478ca2151a131c81f0daa206c39b82631a120d82465c5012866139239ec5e70e7922b655380391555106e5c782a72689105620d8415095922560a380fd2b01224e9af961d05ed0a8e2f482a288a7114cbf5483d8b92175c55e428f88ee6062005c00b051d12e600584b8817f002c05f48178016261a404c00b14f115ee005857a8fa7002cbca479f8016239239dc00b317d196600586588653002c1944727801656d2007c00b001d1bee0058d6a8db7002c6c446478016224a31bc00b0e7518ce00588ca88a3002c22846258016257a30cc00b12f50e76005839c8c17002cbed4603801662c22fdc00b223d1706005972a8b73002c9ac45ab80165f5a246c00b0919168600594b68137002c04d428980160a22089c00b02251626005956c8a8f002ca504539801656ca299c00b24d514c600588168a5f002c60441078016041a296c00b256512ae00584aa895b002c2e04467801618da220ca8b267a297221ac5d50ba62a3a1eec3690741059e310816687472c8cc574353825e4b1c7b4407780ee340a188c9111dc50beea6390ae85e717cc2d042ef92e24d72030c14500c1094e2fd8252859717ec2c442858a064c1c982860f07c61864a7784e4844719ec21a41e9806231da0efd8cd1eb9059e323879e81cb0b2c23340178c52005a030c2210621014e07b83d918a100fe25685010a0a24ba005c2850016574c6a5800b0326077a005c63300a607a401f98fd00a607a401f828501ca1994111804f02ce01345fc955905de100444a80510db6002c01b804100c21b643938d71115a002c67685391aa9088e14281df03d2002c1ba8223112a60340918bca8447014c6a5416782ce08bc1118cfc82cf34ec1108d0a807f07a414286250cd2059c335823f05e6595417d80f71af600fc2b5800b06ea14b42978cf90c150bee14286691b090bce0f4805305f607a4142816729110bbe030800b0a5e14c426b883d0fa635e4b39835283d30a1407280530cd234b2072cd5900a7002c1ba81df05e6077c2978531050a135c3e980530b7207a444a80e505de1b0c1588d6f0a1e3602177c28500a6077c0f484d7032e22546bf86fb186907a602981df050a058431281e907460bba0f4c05303be0a140b0862503d20bbe33782ef291107a614285ab2742014c0ef819702c20f740f48d910df60634bd68603095a140449743f78c8e6472029c28500a6002c1ba81df05e6151c61797ac85e7065c22040e5831a180a029cc3100a6002c1ba852f0a620a1426b87d30a5a14cc6c2866919b634dc0ef8c330df620241fb80e505e607d21fbc00b07ee35c261ac6c500722f9c49b850118e22f62619c19703bd30c614286651b0912fe25f813a80a7014c66b4c2f80e601b42354bf997f233240a28c9297f3050c0a78c9a97e700ecbf644b9898212e4a5b4be1888a11825eec22f0442089c8604bcd856a124a5e2c5152b7e145a146c28d20a52ee607a92b081c3038422b4b87a0ca0bfc821445ba22a116c7dd4b7389ae00e2147c28f08a112f61118c6a896f50948a840a1897a12dc0504b458996084c2484b198ca264124c3c6852fc9125e24b8c75130e051c75d4b158c8a4f349494acd8426132a1e8c23525b902861e880a0817302e45664affad2a4b244524af580fe346205fd601047a176c05f4af188c242b22e8c1dd0ba209a2565c2a70b96)) (q (ReplayFast.packedGroup 6 0x193436186708b171934361866c881702f4205455b8562290c042454595622bea275d89b0d1d13961d888a4817f0fbc00080be89b7314c23344cd8096014435087cd185d02fe9e780bf24d113061d883a88977192c25d44bd89a61b3225dc5010b1512863e3855a893f11e400198cb092611840c28724889b058c18b4449976606ec43593c902aa049ca538449089a3f2c7b186b3038206140738286889b2ecc0978b5e88933f3424e9200885f0614435440b8e96231c2f39426880f583ca2443fb85fa561c33643938bce2b2a1b4c39b23b50cce2f197d909990c563b088290c350c363da88291852139216cd29905b109d61f3827485b313ac3db89ec84eb05ac276881324a658943b186130e1d08de3b89086836b04840da84c8844348dcb888392840b18a416c41ffa4e6579a0e7d0870d6642b204dc09b07f5048609085d90bba135ca2981270246194409b8220824311dc13a81cf0a2a048426b9453124a19fc32881070326151c0cb8205089a10f41d58449095a07fc410412189ae073c13a8515293208dc91b819f0242073c13a8515293208dc0cf9453024e48dcb88821324fe16bc2d496f708ad08de91b9711042649fc11b965d110909d632a82750d665054a2c825685b3514c9af822085ab414c73881a71fe509d632a86c3085d095e202935f09ae088623b8b44839f11dc27d867f0b6a073a102d35f0995073e93c924108ee19442a384d7124a1014a4c935f020e132c10292c918ca073c74841ff866607441ab83fb005d06d69af840482e35174a9e86550a7104d62848038823717fc1a793ba8183032c05a8256816301c40588e8b1d2a046c09a8e61037604d473081bf018104d60588e8b00da4a8208dc4b11c7503060268e4b028600cc0588e8b00a23a8c0278e6d009a392c0378071062e0b4c4a98c2d0dfa127425e8eaf0cd63ae2058c04f009a392c3ce80b1023604d40608e3a826b04ac08d804f009a1e74467411b803e01c4169811b026904ce036807308d602a208dc0b1009a392c0a282d71c763a540c98197031a39846d28e4f01323acc48a84d90e0e1c1427f85448163013c0268e6d0442392c0a280511d4631a463684bb093a128424f8eaf02660b4c0b88e3b091e3a8475983bf036a39ac16a82d9100e3a543e081971b4a046c0588520836b007c03881ee82e304cc169801f00e20b5c09ac1ef1cd504ce027804d0f3a233c7258e6d00c21d5c37c8953025638ea064c2b7010903065d78134810b030483084c1019204cc8bd831501ce070404296ef22d504ce8bd8133018241842608f95030a061c7878dff0282046437e86eb02e239fcabf916b080225b20b8d74122d504ce060897120c10326099917122f603240b8916a8193032478780c120c204cc8b884c1112a3e52064c0c120c2057406441718182418407a84c11f2a12749589160826703048308165019357448b540c1a2d603248b883d902e237fc06f803102663ffc45f81bb1a4e348c8bb917b2d7a5bbc7ca84bb1cfe02340da8f0f01fa043c86481fd1f861bdc37e86ef0dd603044a6957f0bea07fc1248407081609d20dac1331ffe06348a1417182663ffc0c79142826704cc06d916b0e1a39fa099c0c922e205c40b4848f22b245dc0dd916b026645ec1ec82f1061a00e4a0a8d69036a27f2186c0c922e205c40b4848f22b2122c8bb89511cfe02440dd916b22f604cc0aa82f11f2a00e41b486f5061a10b438985110dd6497cb6b96571bfd0da62808a26826745dc8bd80c922e205c4247915912a239fc04888bf0376126c25984af1f2a458408081330e0e0da41df870509fe136a4a8d16b0e1b03248b883d92dde45ea0b8cf0f01fe563c37b86ef0e1a03248b881bb22d60f648bd96ef1cfe02444a8817104d60c641a8915083ff126c21681fb03fe4b8c00983bd072e0d9c1d9916093ef0bfc0a1954a92e313047ca810101fa25c47ff44c182ae34a409b953d22f6130429c49bf87b62a8a4c7c42d2d6d25c60c28f0e926f10f4a5348bf828605247ca935f1e1d2266121898e91073f841958b0890e33f84c1583370029203e0be8204900b63fcb2286728faf17fc35e479d9cda0bfc72547278bfa5edcc5b863e8dcf507c3934611809a50aa305c55d2ff514de5e2975489ef194430544eda51205ac6568804849b09345e486110c2a22fc53244418ca216141d484af0cd90c6e18d84ec868318e4b1241f5872252620f8c2a7133606ec15381f5151e07c42208a850a1211fc1a0816909ed0d0615381f5151e07c42208a8508fe0d04537865514ba220c5628a491a0a44da220c2a70682266c537816b0376297456286e686830a9c0fa8a8f03e2266c52e82a5146617fc14f834f25fe5a9423081bb210e2344c169189061629220f8c2a7133629741528a3303ea2a3c08f812f06822a140f8844114de0d3c44c952c888311bc325812f058205aca8687170e9a1d741ae830483e30a9c1a08a8503ea2a3c4cd8a5d054a28cc3618a8d03e2350c0dd80771cae29bcc168a4886830a9c4cd8a5d03ea2a3c1a08a6f08821b0c54681bb0d7e1b9a220c2a71336297408f812f054a28cc0fa8a8f28ce142c23081bb10e10d0615382a5146607d4547817d069e266c52e811f025e4d5ca94850b059e118409e8fb283eb0a9c0fa8a6f000229244cd8a5d057e1794185978b1a36) (q (ReplayFast.packedGroup 6 0x10600a94910b7e5bec00a949104aa01c403682af003a1a7c0b680411146232415086c50109010600a949104aa0074020886f1176175428086610d21010600a9491085a01c403682af068a007402685f32a1620a4974804111220a84ae793911f063fc40df86f480830074a8588250da214043f98001113d00fe491806b0a0257244894015838200540548041004200fc00e869f001201b4038807308d21b1415c83ef010a0424312891f054e21fa0e0c0410042007434f8009009e012c03885a90b621b14bd08085052e0422020c0a9002a0104469817d11b6140427f88e717ca235a020c041003a02a448f887f2f0223ca020c041001201b4039869d0bba11aa01fc03f02fa248c282890c80830074054869f001201b4027804b00e201cc23486c52f42021408482930c0250c419b89230082247a084ce09113e0a8446240a9821200740b4800900da0144027807301524e54416846926660884099c9810d46226a084c00902125f546174109803a05a493888a30d462622058d31f2c6d02a6a4187fd10e9005605880a902d2007434f806f00da013c03880730212005442a871310b24ccc41287c5263e219c274834907c648dc424410982d200740be884502124e544168ba310bd04263fe8834816301bc03681c1003a1a7c025804d016205f41aa982a816302a4037806d00e201cc00a807100da0134037804b00e621c4342801d0d3e002428a8443087224d425681330bba1b12054c04b009a02a447885628153007434f80a910aa05f41aa91e8815305a400e87d5124a213a00ec009003a02a40368073131a11ac2f180b113225f542ee88ef0d3a249c45380d18b960a9c304985b0fed02c600e898d0aa6171c05893cf12fa5d1c5ad40b1803a263400f807100e6163c0008a36815301b40398b3308a9007606880a90d020024037806d00a2007400d804b009a01c4039846b08d21334200842d129e17f435981830162070449c8837056e15ec42f82a51fe6414c6f7898b1ce10346054807101a201b4004807308d20acc26686b300a2012c4a7806f009a07043618109307e219c470883710be0a8c41a410980de01b40e0943d1c12115c22940d1869e0342058c04f009601c4bd08292815302c405440c98dae5112058d8df0d020024036807100e602c40b685fd0fd611aca0a89831312256401c80bf12f2163c2bc8236816324940588109023e1414064884e8213193405898df0d020024036807100e611a44aa85fd017e00e4a3f40b1801201b4028804b00e60804058894f08d102c60268fd500a2481c24e851b0f7e4c7c0848b73009602c44b4885f0356599a100c00900da01cc280820116e611a49d8850b12d1080602682011fa214644788f6c84031404343800900da01cc100849d244a11a4c6f868100a2013c03880730bfa142c01f8965223a25a405f858e840300240378051009a480c28c95d1292905b6004806d00e611a2084c051009a22d2064c04b001201bc02695d1126902a6064898c8013002405440e18ee2260a064c06d00e20ae445382a7010901060368071057202143c287568013002402080c910be1c7407088f102110386286884a81930324037806d003a006c025804d0382038429f80990452042601c872881c301bc03681c10192007400d804b009a2514350850b03060262020c009008223c4070404180120324028921d11e242b420c810931be010400e801b240220bc42c884507360e64427894b0452215480f883f02de05b410084d8846f0144027804d2416447424e836e8193479406498df069e0b944c088c50406217c037806d009e012c026823685cb01b4038834f056e1842064c90505ca0d3c06488ae85cb241406882e50c23382404245b98c9a1af2068c0d114ee16e2172c06d05c910660268fcc846f070420c4109809e446a070c04b009a0422004c2370d0e1b1400486b301c21424308803900de01b40e088208c2301bc03681c110be06ec84340e180121abc359823700de01b40e080e112d2115e280861081c301bc03681c10d0e0144025804d124a000428880e108ae00fc068982b1076212441b863b12cd0386028804b01c21442308c04b009a60ac42f42378c2208da179c2bf05e5184636180a88aab1fd4c4544c790a21fd211bc0090d8a1acc037806d009601340e0823710cd1156028804f12922614110c5f929e1002630882210096014422a804d098e251c42588f100121554487817d128214042b14555809a012c02884551096002400e801b0632060c4a5893f11ee04bc7e544c78c22131cc6f805111d6215442c894b2472213a263c61104421e74263920f00060144026874b12a9131e11086110f3a0144110804d09a2131c2aa89588f3b01440268fcb09361e7401c88dd23f91e7690a850113111d2e32a96b08c23088436245558a024852110c74b0096014422a82210d862522110c051009e1b0c1108771130a44648fe839b0aaa257490d86650c211dc63278d5e844326340368071119a0adc15291668043007c0108073069624a409582212806555a3abc875054e238a3a5c69f01511c4e28a932f0a250326036807104d60a94064470f82fa5b8a386c5090b9e195434184d70a62132445285390c1631949e44707a41a21ac9e48155294e2b0a37ec3e70c2a188446546eb8c92345a347cb730beb) (ReplayFast.packedGroup 6 0x2eea220c9e713d227bca2284ff07c617243c6420588820c0410285770956279c4f48ce513dd12ae102857708820c0432686810fa612ac5d58bb1037613fc6bb8cf2895710042558b57025e06ec7b6896d1f9912ae67284a18c9a2d74a22812f03761ecc7b695ef1ac650a45e7449f89a200e45ae8bb11776535ca439444840b193410244418c9a1614102c66d291a00e45d88bcf12162eea050c0a301420c042ff94650d021004102851085cf044cc6742058882135c1028546814317fca32864d0d02154c24f851108ee508c2b884d70a8e18cc26580a125920b9cb4a449f893e17fc20092e513ce06ec2508bb31ac62bc2250c5ff25ca120224fc401093619342a986810fa60fec2308fcd24020e6c4f2812f16a911260d38e9f088a4792051c4790d02100432684490d863224c52869728b20634051886a88931004250849f0a1227c40dd98cb08f211845e780390892124c8e181932149127e2ff96e328ca1b0c24f8bce8943174cc658505094212ac4f284c500022e92262cb1f0d2220643a7952716a912ae28285d30d22153c40d84d10f1e3ddc9e444a1b1961c34240c9e708af14142e9842f8376205220dc5010c61091603984aa832b0a9c1c740bf817e2bb40ca8adf21c2492441487bb08362ba20cac9b1032a2b8405f8aed0c86491c41686d5048a2ba220dd839146109164728a30832b26c40ca81bb0a0e2b8c05f835709ae091409082b114622ba4a2982a7030a414a122caeb0a021b148f54195817e0d5c6b38651017e2bb423b84d70a8e2294264891b072a14e430587f1060102fe2178adf017e0d44b7e40bf885e2b7c2fe824515c61a045708ae9032a1b0c57589b10376309456e8001017e2b2420d8a30832b115c56e864d085e2b7c4d885fd0d7a2ba401c824515c62b8434086710dce505457585010902204c9a7966702d2128c4688194890310bc56f824515c62bac2fe8681318a02fc5724457936209145718ae1019313fc064442f885a09145718ae916e626c42178aeb0d86358c2fa858b282a15dc23081bb253510be34c800115810a1ea0a8ab6848b0d44240850b13622ba414381bb039e091482982a714610a1e240850b15d2115c01c89b10c9a1a04a9d86db275210bc1434481b196115c4d88ae10c9a14c42e7987108c23f2c0978ad288af193422b8adf08d70d44c204457885a1c3222ac5770941110e1ab9090887b21cc3e14439a6964a147be41a1833e337c0d044118b9217941d38caf1536550443187b70f2205441e484d5037e13a420898470f4910de0038be883ff06ec472841b0ed618540ff4089aa060d3c04444278d86358c8564419868a03821f8c1bb06c619043b543b18c821d321ccc6150c1e57ea1c7c2b101090dce1e491fe86df056c10742f183aa22aa177c15b0df50b961528084856f05443d440098012136a15ac009101d014e0048052853b002414e42b380122f3212cc00904b10abe004897e854700241774297801223e2149c0090e5509de004837284cf002421b4237801233a2118c00918c508a60048b7a84430024323420f801225ba100c00910450706004889c82db002466c413380123412084c0090b290396004842681c3002462740a980123122044c009188d01ee004848080e700240724071801230aa037c009184d01b6004852e80d700241f8405180120ad2017c009005d01360048088807f225c7104021970e3d7200fc681003a277c32686c319ba1b9cc18803913aa1a3c4eb801f0b16090c9d686c31ac61a6c91187291faa12c421e849d03fa3cc200fc4ff282a274200ec6870bfa1934026801f27765194010801d009e00fc4ea404f80124cbca8883b10522083c33284c5090608c201fc01f0b8e17f4343804d00424eec1a789cf0d22204c9a7803f0b4a1fecc6589d6807f171cc37803e809b142c4eb850d13aa277c00f8997054e1fcc409934f0ff616742a8401f8a02007c28589d6804326bc15285e9085a01344e88021132e09243f98569103615dc39b92e92f9a099c0fc8276809b259c31d803f800226ea010c9db0bc60a942b48577279e0e3a00fc5050a0227442e789d6803b265c15389db0bc6154200dc5e503e500562e28b5a8013005400f801b00e200840f7806f062e00240368051009e01cc2358a37246e0d2401f88f311a621fc48b879b0601005600d8021002a0024036801f00e611ac51b9279007e249400e8679026617ac9998827009a619443a889111122ab43f0404d91fa233c43c86a71209012e09082f08037002401f804b003a242400d88e713064ccc41686d506165034433403f80da01cc01f806a809701bc00495d1003a012c31d80a9107e52cc42f404b80de0024ae8801b003a005434f804b009a01ec41d40a9803a005434f804b009a01ee3628098807f17e4234401b80da01c400d82b9003a1a7c004806d00e611a436286010212021200dc01b00da01c401f82b9286101063228910807f010400a801d00f6248c47988b32672209401f887e80f702a432282c12aba232403d8cbf117649e445b40a9921222bc48385c7120901ae028804f29e1006e020801d0036007c12e806b1246228c48498650bd60382035c041003a01ac05488f310f21dec48040a9848e010400e87e7104a49cc01f92f310fd01ae00d801f00821dc412e403fa4e61b449e3803f0fe5))))) (q (q (q (ReplayFast.packedGroup 6 0x3164ba08d5080b319946ab403d806e00d464e877d0eea1d9c39686ef0e0200f46658059077a019c1e283c7077e35346a48d531a8a0174688806318fe019407580f118b230dc0d4894d2de209ac137842d065a33fa031c703006a3274022852b0a5203f403186c70352022c22e8c5880cb00d464e852b0a4e05840b68aa31a56634467f4063806a32749fb8953061619ac695405d80b20f1c6a98d49078a35343b38701006a327402a80a902c2152463f4059807a332c3ba87030ece00dc01a8c9d00b2353403280ed18fe058407d80e300ba018c6888d4919fe32cc02989f71a5503ee01b876700b2353401a8c9d008a015403480fb00fe344207dc035193a011402a8767006e01a410d80591a9a03b463f8161041e3522076c7670e0200d464e80550a9101fe115822d1a5619ac6a94065806a32740228055034a06a46598c591a7e310468880e300d2087c116822519fe354c67581c705225272031c0df031630da02cc03d027e332a01ec7670e0200d464e803d021e31fa01ec775006e00d464e80450a5614a40c88185186e32cc04781010d8d00d66a8803d02ae00d46a08527097e54f446a8d45093635341e083dd2d52019201ecccb26be31fc01a8d410a4e00f46a683c500ca35443ba87670f021c04ac7976b196603ec96386ed09360f746a24035806a352201ec8d51aa100d601a8d4d02b6308c09c803500c6353201ac3d3006a34440768ccb007a01fc0ac805880ff4d7c02693d101e2066202cc35d1a5500f610d808300fe03b466583d3006a3444295852927a204dc09d935f1966008c07d849b18fe00f40198d2b04522e6c6a98cff0792011c02c8cb718b2024436340ed87a600d468880550a5614a40ab8c570c5603d410d8cb32a7a51749af849b004603ec63f8033007a34ac1148b9b1aa633fc1e4804700b2316406e809127350166295845d0e5e351201ecc7f0046149c292803d1aa608f44df8ceb19fe0b5c1bb826b04de033462c403d98fe32cc07687e50df255e201acd4907a600f469580591996055c62b80a9043608e46a98ceb006a353407687e50e3e040c9af8c7e806b055c6118035027304e42c48d5680b3352401e8d2b028a055463f813f1a9a0dbcb59821b047232cc02c8cea828b352401a81419a9a04fe28c8d4e806b056c1b780a9043608e46a9803519d500f611f803c80c712cc6a8405987aa040a01ac0350a4e149402c806305361e2201ec3d301ee00f2081c52b0a4a0b5c0f140ed8a4e149411783c90b050196294852506f9018e25a8d450092015402c83c30f1501760718d491a2208cc10740598a52149c24d84b51a8a0f0c1d0405580aa332c0a18c9d029231fc08181511a9a019429485270a4a0554aca849b091e3514b828d4080ab01543158c9d0282061463f405580aa34ac0a9814b028a353463f8c9d196a354202accb300ba31fc0a08c9d029a353407f805900aa018c09f852b0a52051c61b80ed0ab61f8c37186c70122316411a83d119fd156e3358d5300ca018c29385250b05051e659805d18fe05346a6866b1aa603fc02c805500ca018c29585290a4e149404786c90fca160a02ec05d00b2015429585290322353c61b808f0ac632740a381010ab635322b1c1030ab9156e36386e52dae123c6a0454f830a32ca1e8c52b0a4e081c13580cd00464ca211ac0e7046a56c4573856b2a7a59141e896028a7f4f447d0452fac362e3a28ac391120513a62d0835482cf1414c4f860f28f5017e02f812f0736059a21ec43d2695136ea4c92c9261113663618d6316e61ca2266c30f037a0d8a262c601095912ae2ed80a2887313fc21c44a38496557a250c0bd054a179cbde87f527f21e4c97894e089035ef424087f4893f27340ee89aa890319ec1f3873c88831da4472442f8d8a156a1f6c3eb07da1b1a009c0132d0d1046c2386d887271f4c9c1935f2b090b9e23e82cf08cd08161f18410836f44cc359913e81470fbc31240a18d725d7a027c3ef259a12b2005c4010d020284102839316be002c5d9864d0fa627c409781bb1ed225b47e5400b872602840058ba70caa27c42ff8bcf01462ef427f81b7269610f4180400b872602844f882050caa17fc360800b05ce013c18081b718062ef20dbc5e30b9206ec27f81b7054e29f2173c0a105ce002a1c9c6c30015081600580a1040a0b9e3618bce840b028c00586c301422ef427f8205176614344f88ba703760e4c53e4205814230940dd89f08143100410284611b1a0814050845713dd0286050850908ae27944f485e70d261fdcc1c89988143028424042058a0a0284102850b0a1a279c5d5934b0d261efa102c00b0c9a02842ff93bb08ae279c4f7804f0602178c42088430a0a174ca3b88150a9e154440d81bd037e0aa43dd8cf307921ea2064c47f30aa0022050c5050ba6028c485842f13d1002e2ff946501421fac285800b0192273c4f389e913d6511427f864b0cf611bc3d987b711fe20744de94c1314a27c2064c00b0bfe5194050850b0fd6193435e868101922eac5d684ff0fa60b9c5d98d6304090b9e5d581bb09fe49ea064c5ff28ca028428580c916ae04bc0dd87eb0c9a1a043e98f6d198603d47e642058d02128c1738934801717fca3280a10a161fac32686bd0d021f4c10283750882127c336887b0a8617ec005809919862bd40008bb10942) (ReplayFast.packedGroup 6 0x10b427089d9028a2e3402c85f7021206ec2888149171622c413a80f509422d64359941115ad05263619417084d01664ec8145171a19340a480590376052cb2695a3029a1fac5bb80390276525444c8670829b5754856414b8ae205145c6864d007219b202cc14900b24e7c6d78084829327640a28b8d0d862e2c0dd80011626373c40f86d52f921f8207ac145171a5bf4b118b7116fe128407a869915ae2d64c168b12821305145c6871d02121b0c5c54109828a2e34326814b16e200740a4814b16e205345bf83f9028a2e34343864d2d4e17f43408351021212b469e85de829b05145c6814b16e2007432685c70a0201dc5ac950315ae100c3f0414b828a2e3432685c713b2128456b8149aa06051e5ac81ff0fc105163f081450d462d620a2c5e5028a2e2c3f08851054e1fd4c458be516cd05160a38b59028a05245bf817d05d905262808cb9104a1b443f987e0828b2dc40a28b7f2a0a4f6a0a2cb71028e2d6434f817d028a101c29b8b66828f1f840a38b670a0a23d43f941478d3e27649368b7f028e14dc0b49270828f27649368b7f18062ddc3219247104a49cc3688e4d0fc1051631d8b132b9211e409596fb09ba0b220a1c343031e0cea0a0c12f1f9904fe331846681f3125c18880f901ae0bec11683c9043904e62e383e70bce130cbde98af086610c428d851f045a03741e182b6826f15dc2f197fc82330f8c27f98110619044619385308097012cb71410fb1c230545f5410d97ea2fbcbbe8b7482074f3c1c885db28da10a41ed959682030fbc26240ada4ce02b413440fd8c8611bc8d888130d2216442cb83a681f719140f940f58a021bf4a9140ed87e6096426f947481c70d3401b40df89fe081206dd113229a09bc74e40d987f63f12067d0d917ba463202cc16300b1032634180c8818f09fc2a240a987de1e7a04dc5c1013502463408170811f0f041b940898c4e0222046c68505cd022e33f827080ff135cb0940698f5e1182023c04703d1019e035822080cb137426f804c80bb05e4017405982ca104a02bc2d104cd014e10a8629040219ba01ec1370276120c0868618806f472c8ea8033239e017401b8bb9238100de01991cf00b23ec424e83c1006e360c7904033a39600cc01b95d3033900ceae98033093600dc79080591f62432402c80572e824752019d1d52ba601647d880371e4242040198053010a19ac8eb803d078e019a019c0371e425d0402c80571f6207f41ec918721b6019417f80f723ae443c019843e80cb070486d4033a30e420403280371e4201647d88045045e01a40198067a37e0f0c0334069a30e00dc79080591f6201141e3822f006500de01b8cdf2395019e49b91c0806f019c8ea805d239e123c8df91cb01e200dc1e383bf23ae215c8e0403780ba473c0b080672102472c07883d9009a086c24791bf006e475403280591f62050c02286dd00d21bcc3b3807f08025a441bd91c106ce5b3203fc05d239e42048e583d923aa019403380591f620bac0c596571d2a263c806406581b6472c74a844500c9019e84091d300ce14648e74067a3aa0164247848b237e472c1ec80672dde015a033d1d32396384c204819f1ab65d0474a85bd2afe09ac37487792d224704257974d015e0a2c8dd40659ab6038c06f80db2286384c74a82eb2cf6105c20f828880b301648ea406385520a9c208405980b21dcc8e54059a102235402c91ce80bb420402cc51923a500ce8409187029e00cc36c86f90d9a1c0c0ad8fb101fa254c7d89081230e053c86d830b237604c4620805680ab0f6c22f804c8087176c1c8963d279e0fbc214936d01e20f6c02684df318d00f611680e3108d00d66a4808f18fe00f46a68091008601746658035186e061c0328cb2806b00f46a6808f18fe3524021805d199603d40488035193a03f4054804500aa14ac2948527021e004c37b808b011a1e0462c845d00c6033a021c035193a023c63f80fd007a353404885bb0e0a00d464e808f322e31fa01ec0590086316401e8d411186352202ccd49008631642228d50808704046a280ed186e00d464e808f18fe03f40548d49007a3504022852b0a52149c06c808d0d9e1b243968783008610b402c83a501f60e7c02e812f1aa6019c665820902ca03d41eb8cfe808714a42958035193a023c63f80fd015201140768c37011a1b2438286f10d8e04046a28d4900aa040c063880d27ee25341cb826b008607ec67f95e519d601fc1138d1100a634aa063cd49006a3274054808f18fe03f40768c37008a14a4295808d0d961ba402e8ccb018e5b42081c035193a023c63f80fd015201140768c37011a03646a4805900ba044466541019a9200f46a0836b2d9a354207dc5290a4e0f0c1cf40ed9a9200f4b2e8d40811f00f46a0848f1a9a353c04785191995023e0768c370a9e0244054803d1a8235241e98035193a011429585290202023c36487050b7606ac6a896ef18b103b66a785190322332a048c49b1a9200f46a0803501223272054c03d1a8200cc0188c7f186e0644665848f0281024624e8d51126e3512032c035193a011402a852b020200cc29480130122316408c86f70f02022c2938d5130a65764031c42d074a351202cc52b0a5251ba01ec0591a9a1494294803d19dd017601a805d1939016601e85290a4a01646a983c706f901760d281a91966)) (q (ReplayFast.packedGroup 6 0x358c0728b3903763d8c0978b1681cb193436180c303810346068834b3121034600b80690a2e11fc01a865109d204cc1a584fb013602760c28404813706ec83a40698d86629201ac0350d86629401a96210c9a1b0c00b84610f2e1364a2c89a713de27240618a1a8097092c33e85e7054e60e42e587f7100249cc399861f0daa1ff418e979d07c20f941f48365058a0b0cc038880806b00d41a58797002e012c03489e5140e1a8c4ce4069802e1e5c01a834b00964924412927300d2269c4f7975f139101a600b8797006a0d2c025924910521eecc3c9839133209644ca404b941626ac4f98a29139a179c0684035b122005c93f85af2e0605a42e185a9246e5c443cb851709ee194415d803530f24d3441488250f7649cc025899d1336269c3f08873002a2692025d8390ffa27ba01aca0b135627cc5148a01049600d4b3c4017b19601a43cb80170096291c4de8b2712f62c92025c06918061e5c025800102d209b45e88bb10e4627ba034cc0300d2632c04d823300022a744d3826d0e462af204dc0693196300c00b8a4d132a29640dd804b02d234545224069b196005c03486a30002092c4e688e50ed649cc119832080d3005c601809b0f2e01a45a88c07069609b41aa88932c11026e5148069808209b200bc1f70f2e300c102801713de28a450787db134d005e102879705a608241028c030f2e07dc034801701362af454e8643248e2094025927302d2520a04dc1b3057e092c18e92890ed20d8c185826c80d32f4402bc1bb0c5e09b200bc20518061e5c0fb83f9057e005c21b85dd00ae092c18e8761272a4f9c39b882d0292047202bd2370bba08140fb83f90cfe0414300809b0e7603940bb818d00ad005e034820518061e5c0fb867f080202740c385ab002e1a54175829305de0d54c434187857e0d5c3f6831d0ec24e549f38737105a04740828ca124ca1744204908a820b2af41798a3e802f01a430085ab0d2a005a04ec2bf05a6091c04e831d0ec24e549f38737105a04740828abd2a4a2a7208ec1871835041665092650ba207742049038802f01a41028c0303ee19fc0d18293033e045c082865b0cca0e740b4817b002e520c1929395105a4ccc55e88c1183501a61028c030f2e07dc16994152742516434d84370b5216c413481690312063c034811d03c606ec4d38ca11435078e0f189a71436077481e41e3a9061d7c9ca874f105a09b4a9387e7180d04769ef963303c501a6a2c82d314f627bc5e181bb03ba42ec22190ad023a40f4b5c806884d3081402541f7b19607dc13882691356092c15f879705a6012c10481690f0e287a138c1f704d20afc0dd822104df012c0b48ac514d909a62f28259857e268c119c16900950816361872683ef1e5c0fb82b1017e0a94102808504661b0c53f42338f2e07dc10285cb0f2e02fc15282b1010a1b0c4f981bb31b5081605f822b133206ecbb941f7840a1e5c0fb8a7f0d86142ca3341f78c02300c3cb81c703ee2ed44f987512a4e2d820fbc7bb0f2e0b4c33f81c7176a27cc12c83010c9e294416581f7178e07743e98b6106aa04bc7b84205980608142e582a70f2e25ec11989e6840b300c3cb8a7313324c44413874f040909663cb8a7f0bc660e212bc209178508fe9998ba3064908e6a118571048625ca0b3c5f102cd032628480c882db06ec0b642358692089c4bd85e5046a092c99f9783069626ea11ac97b139e5e041a589bc8467190c00d422b898e185a114c5e5267a20a43dd9838844f1794c1c87f5249e4a4c07a4225812a2f945e34221abce4fc44724095854e08740e080f5049649a4a568043279e075404a85771156573498a421f8bc65c4c2aa418785a61ec40c392471806190c600421d861657b20e0c1c12c4208740e38b9d0d86087a0e3c6c305a6071a10fc15900160a841c7421d8d864d220e0c6c305a60c640e082f906b5071e1538085245a522434741c184960c643618d6328b2347c3af87630e9e1edc10d8bdf038e118439484d71802070450d41c78d860b4c66e8727180251140e3421b8d8613641539385010906a60d4836c8397194433f8585042a4c0429684af039624ec4e342158b0a15ccb5c9300841f19445f28256802f005c2b6412199760482104c5d924fe4e8433f804b08f205dc0c6886b0cb619941e593008233172408c4205aa4e296a0e0d52704d903de07b81c12e9e4c02100cbf3010907ee0b5879483e72cbc5ce8bdf01862a2a0f4c1f11515078e1aa837e838f284c0c3c187167906a6b1996012029069615884530109067615882e483331a8c59041918d862d0a0c3c7e1176e5d7c944876911ca302a0b8c39b017a3a5a0b6c2c108de05aca8687170eb905960739553088d058e032849282c3105424c415b800229120acc00b017d032632a97850191055e57c8b0502ab0f9c1cd8d212c6d027e9ab80e701a603342fe809f307905462ff92fe829f401474381a720dd0536bde90853131052e4f780bd1749052693295e10ba1051e081805580aa51b20a2c601013504260b5850105b103d65c48059821205145c689d901ea2dfc28581bb029205145c6810901ea2dfc2858b7113b2016432985f71716051c5b385050879051e07a8b7f13b22e2cae2814681eb27640dd80f5171622c46d940f5821205145c680f516e214345bb89d903763094b108b6681eb) (q (ReplayFast.packedGroup 6 0xccc0218b3680c72abc32783b304290016bea801b000a58845a4400580ae078429297d50bba006c026867f2c4248dc5f28a59164e0a9c12580050aee15e45a6864f09022cdcb5f85f90116018c0e6856d08be0eb4056981d15a20514165802f00a2019439040ad8fee49cc050d3c71635018e2ee98770c9e2f94b5f808b08f6073464c819704ba01441658162800b5f5400d962114b22f9459382a716364f1c002876080af5f5400d962116a1013600b804d00ae5f5403196211685018e00b8be5282a1b0c6098aab181a5e0c5df4057809a005c02b80630d86304c5558bdb181a0774153863d01261d24aaa8b8481271cdc3dd942d0b3e622a031c057002e1b0c60980011685015e0318057002e6294527821b167d018e33f82d3002e013402b864d0352126c03188ad0bea26843738a6312860502031c64d002e07040e3806301862eea031c01706924cac158845306f1015e0268017314a2d0c00b8c0d15560b4c0ee8c13054e02149c293df21f101362ec804d00c6024c9d086c3002e2aac5ed8c1300ae2e12049c535002e50543618aab012a304a031c5d9002e5164bb3819080af092c15392f30eb61d840ea87bb260215dc683404d809a236400b8bbf17321b0c00581a4809b005ca0a88d90d862efa00dc01b009a126c46c8057020a001a02bc8d9295a4f3c02183010aee4ccc3e8882914e21eec24a8ba4809b015c00d80630936190c9238825263e11bc9fa8007282a48dc34f8017279e0e449348043047a143c049838d0cca040c24c94a50b6a049c392804d01ee03ac454880b0171024e34f849b0c86491c412931f08de4fd40038043279e15dca56927310521eec15f975f1a3e5d4c04987d131320c92049c59f0aee181454a406380ae006c3219247104a49cc049975f002e2a9c41487bb09364e4c2ec80a1000e57a42bb93012d72347c2cf988b05561e3c2d2840f111e222ca41882d0daa160451c8d75154a15f426680628143005ca5693cf00862a942bb923f1521024e00b8093167d015e494801a808b49bc923401b80ae126c00b804517ca001c05081e300362cfc23793f50f6e20ac3f38b168037190c00b9311104a006c98f82a7288a293a050c00109362f940038643002e491c412882b263e1c64a22834702d22e04a8a8a14808b015c02280a126221e82050c49b002e209498f80a12faa001ca22800117750286523822b1649011602b8643093619fc9238829104e209441687990f764e7498f92730daa028423793f5000e1774bea87b1094e078c056804525e64f1ca5f92eb048e167c2d2854114aa28b407d82ab026204045254131886610c40a68564808b01142f28b16815b1f840cc8b46808b190c923882524e64c7c237859b0cf2209c41487bb0f6205cc40381870642078c30f84e307d60f9c0b782c3058a4e7441686d5094e01149fa882b0da61cdc9f380ad0c2e15041f686c90eea1e0c382813126ce12a426987a72db20e7a056c3eb08de011446f8a5507da1b2491a86e50e0a02b409881d9097a4d9a0f1c1e1310a29520c3c5a5063505ce1cc8a448143024c3219247104a49cc00b8aa7278e2e02049c01700021a8c52740578c8619e400b82d300ae0c6415f83152c0e168c92397530f761da44129273063e5d7c68f87e10a82167c049824f0c7a21a451e846f08e6223c36486cb0e222a9c0b981bb0cbe0d8c15582a9061e1b642bf860480af0284082834924fe170c02b846f27ea1edc6574057830e005c02b8a14830f190c00b93110036209c153874f14c6549c4d041058c86005c3d68a750bae2eec153801a8143126c00380a108de17745f2927f01a2088c5ae846f044608d452d40d18fc2089c5e140a1802e2f9453a822b17750126325863d2c5501160248045095100d683a917f06ba44ca00bc1052c4204141f985dd0f2e034401a80170a6e05a493f818f031a10a41ba818703ee078c4bd8205111a02843e585e10bd617c4932832514a22fba102c105030e00d42ee927f002e03443cb853702d206340c783f303ee078c4bd842906ea2e94924882927ce499412b41e38376081453881e32491081615f83f530fa268a0fbc1bb1a624d340f1c1e31055061e08280170a6e177493f818f0312063401a81bb10fa1e5c068818714b22c9c4768b3700962d420c3c0350376041400b85370bba49fc0c681690f2e061c53f94830ec6078e369852109a221aa0c3c0170f2e00d40c38bd11752179cc1c81a3999e23920c3c035020a0fcc2ee80170a6e49fc0c7842906ea1e5c06882bf2ebe08843b093e724ca082460d4105802e00d40688797020a11840dd818703460d5484396e931a6452415381f10b92078c5d191e110c620ac28b85770da6148426881490a39078e3cb826f14fd068e0c381050f2e034400b81a314b22c9c4768b3711d2012a0d1c187002e00d40688797020a34c45d188290f321eecc1c8a4b1492102caf4886d145a15dc1ca820915261f842bc8a52830f04143cb80d1002e061c5a88b3514aa2c942518b2e830f00d40dd801701a21e5c082846106aa09b4843830b2312052657a92a0823b52c42984105802e1e5c06880350cfe3224361864d309e1b9c08280390d1e162c12184b110d5041636194591ac6193423081f3020a002c05f8a7b056206ec1509056820b358c0828a9d03763d8c0978a68820b) (ReplayFast.packedGroup 6 0x29ac280932514d10066534800514da29ac98888250da2006400085050a02291452e8a63125e571452d4017800a29ac5308a690036007400b8a630c9a11bc28080390d020064409934f2cce4fd40b4816b14ba296c3e98015069e54a449580cb00dd00660028a6b0032056a00bc01714d1013600080068037001452f8a6b132e006c40e86d30002291434c8a63002e142423f94612dce297200dc15b000a265c535863b0d3251245318a5d3066005e002803914d65724c658a450c76005c93c80ed2b8a05a452d8a3510264a24a414017800a2984535846114ba14143834015800a28bc2f48a6b054a00044c38a44800f038c002c015000a001c3618d6319ba118426b8728802b58840034005802a001454e8017000a005454e800700720b4c36194150bea250c26c401780022932003c015000a005c00d804d15322a74031923701be001a031c01b009a0054002801715320d2453987b1133d01660008a9c809b006c00a80170cfe01340da854700d205a415d8a7507ea2a9a026c67f009a48dc26b812128a613240938602809b005400d84d700d252641ba804d133604644d3404d8f6229ec06f8a6e803700540028aa100d229fc20284d708ee005c55589ab02d606ec21c8a8f246e48a40c681211fc50056002801500c6006c0008ca9180d006e002801500c6024c0508477002e19fc26b84050a8e526408b82bb06ea006c5a88c13009a306ca398be907c613fc6be8a28803719fc2a382bb0442273433f85470576088415385cb09ae52641ba8405022e092c33e804d043a025402c971109ae11dc00b922901162e14500801b144902860498b3b180e0a9c10e8b7c8127005c0498bff176a0d245f28c07023e0a9c27f93868127005c65484770cfe135c20285472932045c15d837500d22c9c5df8bd10b960a9c0268bc72e2251cc9148ba101160f8c27f8301081a178c3c887ff311501a646c820e80c7001403180690d86358c26b8cdd050d01a636194152692086c5d84063800a1b0c64493a100d216a4a3281210d86505410d80e51671006e1f1821e802b08ac34f8005002e0054bea812b080a2fec21b8b791a021f9c0b48825068e49cc9e38bb0802b08ac002869f002e00545fd801b17620d245f28513086e13fc8e8401b80822de200ac69f002e19fc202854709ae045c15d949906ea00541a4819300360e44045832500c6107459f868b165d018e5dd8b25173a4ccc2af806281172abc0e584610e49018e27f85d707c619e429385eb266620a4412878f0f9e4c7c12f8c8527e9006e1a484d729320dd433f85470576101408b801b164a0344026c1dd0c7a321a00dc405069219fc2a382bb02461a7c125831d272a20b499983250576092c18e9395105a4ad4997804124922dd200ac4d7293219fc2a382bb0ca211dc34f9711246e49fc1b682130b52083c00a824b063a4e54416823f1a4a5d0a00ac01717762c940688b9d03ba13fc8724005800a0b4c00d804d00c6022c00a944507c613fc41e87b5269e1e3c3dd87bd01261f8460d82a73072146cc0e840d1a0e178c2688b0306ea15dc60b88a1093219cc165949e8127006c0268015288a1ecc031800508de19ec54f8a6d009a19eca2287b308de2a7c3da8b95054e024a00ac01b000a018c045804d08de19ec00a8be3151e01245b6401580360014031808b009a11bc33d8be5014202b431e801514fe2d84024c525009102b611287e0802b001415f801b00c6022c026867b08de2f9405080150aa602b43f0852514da192c370862306162a7c3a1876903b6075c16e83032eb21d7ca4183632b1e0a0c10340ad803601340028063011611bc5f280a1002a193c15f8225054e0774125822112c2617c9b8821d0e6a1cc42bb8309061e1dfc3a3939d251219cc93282df064613440fe80ff2b56129200ac2bf08de19ec0e4801515724a345c84015af9e1fe400a95d70449005600a87e081432af45e88c1b0a4a18f49468b9481170b4c24d808b246e005c28a8043279e0e44934850f02061634a5287250b6a03dcaea80eb1152202c521408b8116126c21b80a111b22e82050ca8f054e08745b6408b809a0f8c27f883d288a1ed40458abd0f724e5446c8bd1278e2e52045c7370f1e0b4c13e840d0b3e17842f1837514a22ae4178981e80c71b0ca2c801b009a0014361934905a611bc33d849b00c6022c05094450f6a1ecc9f387370e8e2a7c32686c3015a15dc337830914d218f40ee977f05b60562056d50f14d1028600d804d09360014169808b288a4d3c3de867b00c611bc3d98a9f09fe071c9a5899681171b0ca0a864d0d360d240f9803903e21364120808480c707043f04005800a006c24d806309a2022c1a5812b00d224a41498bc112d5022e04580a101862d42050c04d0936086c0568b310366511414987b906924e540508b268117022c52c80c38d86358c2fa89430e51022e00080691579018e03181bb009a126c00b808b0a2602b41a5800117d213fc5ca88932c6902b66128b308117126c03480c30d863224a2284ff01160d243dc8a55164a4e54125925480c7013405684ff00c601a4061ca4904362cba056c04d31c6126c056806380c62cc2056c0690d862724045c0392445018e0008a2880af13b4220400580ae001446c97d5070e006c026849b2c420e3452c8b270b960a9c1258063169a)))) (q (q (ReplayFast.packedGroup 6 0x1914ae2899b0ba61414a7c40c99356005420c899912b632fc3f080ed1335026e12b80598222005404d810d02ca06ec064805906a6587c84690bb30e225d4356980a8193032404d816503760434088810120f9059604d8015022226640b2847f28c2266c282947710264a240d694be82cb0444086809b134e00e400081010e11043600a81b3021a05944d38e57007257244ca4165822204344cc81b30136005423f946113361414a3b8813103e4a2436a94bf248605a42438994821b026c088810d06a2097423f8655180661540b296e302ee18ac210802f2a9e133c1e785b304a60ed212ec1b301360054088953d00b204bc7d681892dc5016602c825c821b0054b74809b30ba54f494b864d2776610454e93a931a617fc13f91488137005408885090a16043408080070d5e1acc041809b037654f47d3812f04bb29cc35f8a4c821b09a412f825d01220054137812f044e3e9c355810c84df142402c425f84ba1acc35b8037021b04340c496fa84bb142400a868104ba1adc3e9825f04d300044d3425f8d6e1acc28481bb1eda04bc32b811f00e614c212ec50b04ba1ad435594550105097628486810fa609743eb82b128aa080212ec50b0a120054357808303763d740978058813700dc357809b010509669a19244822305f432680e1022201ba12bc257002a293c185863b04b2207c36a940d13410966b128aa6847308e4202425780022a9a127c501229507be01281ee842b15dc10a424d806e3e9c3598fac845f4bac12684eb0ec61edc3444227893604bc69c4215ac3251220d2c215043e06941588085018e089c05c41d183ba1dfc3a3950f24ca09ec16f822f078e3efa0d3c12f19624dea0bdd0751d1a621c0d393d12015004e68f8363049e06f4009415fa63e1b4420d41078a0226d2041c5b90c9a4eec041826d02de041c29882bb02be14144fe95c500e603b493c89ef1392286c0b4863b0b9a528a0afc64d04da041c298801b02be272403995f123bd057e136830b2315041e0b78511142a11dc26b94530a02534c08b89c90c76603c11f4083810611e4326853116e64eec340815f01c2041caf891b282bf11e42499229031a13ec443882081072dcc9dd864d0d0214442a384770106041c04682cd09260a5c248825b02f2105419f81931041041e000849315661244083829703a2105441081932365020e2308001010604048d940838d024eec28885470c9a023423b8b730b72020c339860b0926057c74884da8107118423b864d0cce020c9848c650921020e34086030122020c03e82b9070101ce93c817b00e505c600089c082af055c57d415594420554507408f97f6285457e8bed02e2303a02fc05f1429007600e808f242100665f981e308a6140400c405f97f62bf45f6805f181d09162bb824280bf080c2f7805e81a32e7400080d1163a373c40f86d513c649145a942438ce6006c336423f857a5fc211dcfd3240a488211ad23d2f720cfc19e85b704b60b3c21d4233830a5b8a113c63b2c5d08960c9803684472a9c280808a843f078c1c74005800a2be210dc11d0582058a005c00b17390866265829d0a21006e00d86692b9104362778132800b00140864215800a10ba109c0051071083e002846284130014bae4097800a025a087c005021d081e0028488840b001417141fd800a0862055c005015507de002977683e70014bdf41e3800a50f20f0c00510c9076e002886083b300145af41d7800a2e0a0e6c005159d072e0028a108393001450441c7800a26e20e0c00513bd06d60028bb28353001450b4199800a2ff20cbc005169d06460028a2a830f001456d417f800a27c20b9c005144505be0028a2682cf00146024163800a2e4a0adc005183105360028bf4828300145834131800a2faa091c005184104860028abe823b00145e74119800a3042082c00518390406002834c81ff00144e540fb800a2d0207bc00514ad03960028be681c700144ff40df800a2daa068c005173d032e0028a8c8187001452040ad800a2aa2050c005152d025600289a88127001453e408b800a2aea043c0050bbd01de0028a1c80e30014580401b800a006c1a6865d0a62023416682b480df01c491e82a306860ff41ff82cf005d018e9a0942680571a0c2428086803719a49e498f90cd221ac32e853108f201a4031801b0d0619a4333810731961c34a53806f02f6061403b95e309ea1abc015826703a210543b2407780c619a433397f908c21d92037d2792df65b3c2d7854c80d3001436240638476197408e401b800a1b140be84f90d6605fc00d401d879210aa00dd5ad05690066441982a802f271c2324015800a006400b8a6b00c629a42e3801b003a300c53180152d4a01dc52d4063800a006400b8a6b0a0a140452e983314c500660028a6b00de29b40348a5b003229840318a631806297c92488250da253043f0892f148a11fca69812b09a257040b38a5c80df00140348a5b14d629b44978a45003229840318a6308fe1a0c2828c0314ba14dca3094d302f60912034c01914c2018c531847f00d22094368806f289e2972037c005003229840318a6308fe29aca24863b0ca216845224069803229840318a6314da4ccc53389572492297a031c00514d614045368069102653043f0806314be010c52e828514d101a60028a6b0a02493c65c4063800a) (q (ReplayFast.packedGroup 6 0x1a0429885870fa600ac2ba83a903f2537c0ef8753044a1c64a01875d2bc6320a015c3b306e204ac01540c782de05341368167025e04141cd87d301b100b632687d7071e00b411c864d0fae031a016c02d0c9a4e9411c86bd0bfa0bf401c80e301ba1f5c07c836929ba2dd207cd86113ba19ba071d3a5047200b401c80dd0c9a1f5c158808505422ad2016c02d0c9a19c411c868101c500b606e82390c9a1af42fe87d7274a5a6c1dd83b92b0e00b433a97ab205e12da06ec64d0472037401c86bd0bfa4e9434083fb0ce2038e40491e723b5037632687d70d7a17f457c93a5160a0e6c0a082390b5253d44db845723b648bc579402380460332019c669006501de1a28af480930644023c077008e07cc02487bb02de071c2f4988b01c6176c9748737012a172c12484f12f7a15dc2a681d504ca559413c4077808e07cc02487bb25d205bc0e385e900ee171448e860702e615dcbe681f90fd20252025c64d08d501263b7804702de000410480ff2fee0702023c16f0092038c2e485ff008e19341a7804b010661040e58039035202ac1f194450f6a1e3c2068375092212646ef82af031a5212023c04700be05bc0bf81db03c203e2023c1c102de012407185c90d02011c32a84770a1a01fc45284c90a8e135c0b983950a72182c2f1864908a9011e0e081cb0092038c02398cb0351011e0b7864b02fe0b042e4846f07c613fca228c2525de1ed43d987b9269e06f4000878f0e9e4e5436a87bd01fe1c2c20693fb2ebe146c18583c5008e0d82024c049039605bc06e805f0fd6143406a40dd8092072c0b785ff085a020c11c86b301ab000c23b80d50991012e2ff834f2d4a020a024c049035211e402481a9012a02240bf863f02de017c0ed81e100950226044944e8093126c27080dd01fe043432695030a2201240e0410d82fe05bc06e80ff03b607840e0804900be03e6025809481bb00040b7404988de19ec0b78095054e012410e8077095605fa06dc17d00dd02ce034921c80bf072402f8a07011e280c0528a0b0166145c47d85cf0a0a27d2052ca07014a05c2047ca0700be023c0e480db01ba14242e7811b13ea26cc282896681bb281c50585e501b6072450385c700be023c32884d72b8a090c10a89f481b711dc04780b30c9a036c2d089c081b702cc052ca07011e07244e9975b13660d3c05240b3940e017c0e48a050a0261ac409924f14164cf44e9405f940e017c0e440a58bfe020a047c1c913ca274c05289c10c76023a052c001140d023ebfa899c80270c2c009823e80bf18ec0b8405982be18b200cc5f7010500169dd80050316560cab8864d2d4e4f049dd85ff21064ea400285cf0d02044c718848f091a0e2c1c892c91152163c147860b03c6114c0638501047500162e793bb0bfe1934b5394710bc21a040898e3102d22bfc02c93a9210624b49e080a507160e44b9792c90b1e001401c821704da036c0ab805e800b2bfca909471053202cc2e78169115219cc00c831705a6000407c808f02aa0012052c64d2d4e38c49dd8681022601642da85a90852565c26e849880b316d42d484230b9e16dc2d492c92b0602940c18267059a050a002c0051749011606481bb00b201141b14059826e1dac3b486d1249e49da022c0c9026e0c2402287e12826206c409881f27ce493c38a86d50a7a1a941b28ba30fce542c02c8153021a13543d587a30e821c0c15680dd035e5d2c0d8410d87920f142794059a826246440e404582ca005c02c810d09a20112086c0690ce1011600b813701da135c086811f0c8607a402241658c4e04dc064801700b2059432880150e7205a468a927114e5059600b805902fa194439f41378192005c02c81bb157a005472b800114b104362e985050a45005e04d80c904ae1404084803502be1b544128cb900d200dc53f8345002e296204dc0c9013603f628081bb02be1efc28f40358f72207c20d4017a48a0052007c09b0192003c0dd81091c1a29ea007c0c90d02151c166865508ee168426b800f0bfe5a941a78255006a0ca491480b9052a20141068017024e124a00bc655007a0c5c2658017163102e6916948b007a2c640628938806b0d3cbdd8035245a51ac9cf817a806b5eec1a781512aa651a457a8034801f032407e80150caa11dc2d0809b0562003c0db80b90a02008612c94e2801f005432a84770b42135c00783292dfa48a401080d5a6be124a010c93901a6035457a81bb004103f632a808d08ee168434085470fd6508ca0880370aba2bd4102832701a6330c49c40c9821a266c07e899f0192504c3f093cf295a010c2bb89a5133a48fc9ee81368193269c409934f026e2674086899b00861f8431c8525019226ac04d80fd133e11bc33b8001132a1b8400a4139837e147a09bc0fd133e03244d5809b0a0262ba086c0fd133e03244d5890b013503f607e85c7134d03f64d380c91356026c41988310a021a4440d8813103a1e649c987bb269e1b4c07e8139133903f623b89a7019226ac340850d099201fc26b88a50a8e18dc00a89a52ff60e5409b40c98192266c2e98165021a26849938503133a1a4407e88132c1a2692064c0c9133a010c0b240fd898203f20b2c7e12826204c92787e70029032634f80c90ade268207ec10d134203f44cf410d8d3e032207ec50101f903264d580150192265451d89990c76) (ReplayFast.packedGroup 6 0xd949b781a71539004e020826d001609ac1a880b30096193434180af176227bc0a5812f03761f4c7ae953b1c85002e1368041016602bc0158013176227bc05f800b24f201540b48bc32a2a5344a09401384da010432680b3015e00ac2988013141e06ec35f8b3900e6195c08f401380821934059853108f2004c099809d136e17fc01598cb010601cc3f789fd08c21acca54409d802609b405984790082193409996fb02d252fc3b187192a29004e020864d015e02cc341826d0fa6004c4e4812f02020932009c0b300560104136863b016e217442d809d13fa19042c985d30a0a51243b5847108e661bc40c881304a21d1c9448012816f09b4325812f061600ac13682c107620c12020c0b306aa01a405b80c704da28a402089a6818f01a4057826d0056031c603895f24e1031e09782271f7647b484892c70a2e112480b40b7815e09b45d889ef0376089c84840b3942a02dc057826d1026493c3f38c130c9a1a043e9928910321d3c5fd812f2a4e093459f8345018e2eea057c26d005602bc23b80dd142a19442d08b3f0c760c2cb4f80b281bb02bc5dd826d016e204c94480c7a78e2a9a057c0af017b632c38640b38056504c3468c0b0ba602ca05bc02b282651e460580b380aa2f6204ec02b13de0afc31d869f24f205a436f813681170154a75407fadfa020a035c7e704d9019e069809880cb05f41514055a79e010c033806b24d208f402a839100fe16d41f988030932199403280b7084a21dc075880b0a221aec0d2407f8086040a02ac07f07de49a49e7823d024e015203fd3cf01da52b4033857700fe2a9c55a8a95153a088c1d1407f80d64f3c07694ad00ce15dc03f8b39167e2d2c59a87df139101fe01585d500fe49a49e7806b2d72116407694ad022e019c0ea863b01160c2445c82e08117561c08b8577013a02cc2878325005618ec2ea87dd2242482440d88130ab2155c9c9924f2c5a022c60340b38d0a19341ce887a813b00ac31d85d50d0a19643ee846d10321d1c16f82bd16ea57cc5c0408b8056022c5fb83f717e1022e91f929d183d01fea56806b00ce4f3c2bb802b00fe0c045928bb114f62e9491f863b0a5d01fe07694ad022e01ac03393cf0aee49a40ea802b0cee01fc2ea824b01162ce459f8b4b166a149c2f6923f07ce4dda045c5d5022e49a40ea863b057e22f203fc02b14aa2ad454a8a9d0c760afc16f93b9247d01ae93481eb279e08f41c885db00fe570424c847d00d651b421480f100c901fe93481eb279e08f4092812900d6051a033c4d703e900ae0b781bb02c601fc08c8067023a05ac0158ac5032d00ae654802a80cf00ac033809d00ce1a14015808b066a151a058c50d09c9022e04581970162058c185816f037600acb7e906531f22bd411c84690cd22082058c06702d205bc0dd8069006e0624a7f408b8d0a00ac03dc345058e11dc925812b027e124a033c02b016219540338197068a0b1c03d406780ce02c41a7816302de06ec169830b01161acc15881e3254e0524896408b8162058c1858067069e05040b781bb00561fac0a6808b03c60d7ca8c40b182de06ec0918163298618bc0cb406782de06eca74819700ce048c317816280cf53a40cb808b247a05bc01596fd02c60af418580b10bfe54a4bdd8635059e503426b876d0e8e09ec0ad80672452118441040b182de00acb7e814d0376050415881e3017a449482988d11ce102be034823880ff01fc0588169015e048c0158507029a17c41369293104a49cc05994bf023902ce0be80b1805601fc283814d015e048c0b780b12e060f7c443826d0c8a1aa405d8069037618bc0f384b9032d02c60578123005601fc283814d0be205bc136929310521e6405980b1028102ce05780b306aa01a480b40b3815e048c015807f0a0e05342f8816f04da4a4c413874f10521e64322821b08fe497c072942703560c1c0fc80b30b7e16d41ff92e6816700ac03f8507015e5c0a03fc0af005611fc03f84fd110e02ca03fc0af024601fc0a685f104da4a4c4148799005611fca30817701ca58441ca859909ed02c629b94db01c901fe0578123005611fc03f810501620474999882524e649040b4826d150e022a058d845005502be01580af18060532057c42d0e1a00ae0b1816f02ce02c4091802b023a031ca8a816d03761c6c08c8ac50f9211e40cb98bb29a500ae058812302ce04bc015834f01b206ec05740d9b0e24b1ca9440af9eba54c40cb830b02923e62015c0b1024619340b3812f028200ac08282030376036405881230d021f4a015c0b1024600ac0b3812f01ba1acc34080af0562078c7c240af9c9261c405740dd82ce04bc05881230c9a1a043e982b103c63e42015c0b1024600aca08821e81b30ac40f18f571ef25ba410b40b182ce02c406c869f025e0374a6683452986362c1ac8fa681bb059c32580b10282491c41292730d3e047410d81e52786257c08c40b181b202c4c0980d902ce1a7c09783552b924e0c0348fba81b3059c06c81968163059c08c81e5023a095406c8197292205a40dd80b081b3192ca93874f104e491a058c75d2e021c5c2ce80b0818f05bc0b5811902d209b418c8167025e00acc65868324f25b8c1c98461309100ae0b3864d02de0474136802b306205b408c402b8c9a1a04063816f02ce09b408e92610a2206ec2fb812f0c9a))) (q (ReplayFast.packedGroup 6 0x76007811b069e012c007834f004e00245b9811b000a00ac5f085ff00f20954326868508a2113c00e401f869e009c0048b73023600140158be10bfe01e412a864d0d0a020c0208451089e0a9c00ec0870752201491e81890b4d003e0128005012e00f48b28025000a025c01e800512da00240078b731151003e04286b32295001600e85ff305a0d3c04480050d3e00240118049010601fc02089210146007c40c8813103a176c3a3934f0da604e40148169001e599c273884d141a270c309862108ea0742007c9c514260c2c0074029803a0d3c2ff800916e6008c0419529059e00d2011c01d069e00b400e8009069e009c5b9811b0112001406c802303121444c1584451041008e00e9529059e0d3c08d80890a2200245b98034803b0ac401280050d3e002400e8049135e264c01d8921103e1b540178361135a0c24163834505ee0bd4af28028803b007415880050046078c8a586b322e5008e00280090136248440f86d511c90076158803d01090016004800507e644dc01c808900ca0384c0b8d3d02fa513c359850b2e2a0ac403b82012542019a002c00500465a942fe80d9001200e41a7802702361934c16808d003a00d691e80c1052d007604682550146176cbd484010d0a0624197818d031e05e424b849903da0a5c1c580a91266074c01f81c32876082ca3e8281009e169c08a801d0ac208b49b086d904c2258c7914023800a009434f80350086002400082070046140456a8a39005e2b1a011c187018601c40e681bb03ba18f41b287452aa900160028051008e1934046800916e61a14158820700b2016ca3883350a8e4b1c288802301ad016ead6829704b602d40cf953b014d016634283270656151c288813d00b6008e9d49166800b0144023800916e6009c01682b10a2200141579229004501461a7811b009700b42884047804a1a7c01ac107009100b634f80092dfa011c025802d053e0ac4c2180510156017c2f3803480a3009c3428051065e151a028c2b12fd202e2016c0472dfa00240169843005602ec02882a703e20104022820f01424d2c2f3806280a3011c02596fd08c200245b985a6805b012cb7e804708c2009401e8381005a006c04b91648097431c0134047804e431c0138cbb008e5bf40418027068a02e491e864d008e5bf40418009004e2dcc0119529005601e431a9561100a066c106935f0962132c2b397fa804700f4146802305a9011e2ff82b10bee16dcb7e800916e619343428047068618d4167804b25b6132c357863328ba0dfa025c5b50b524b0c96495712b2e5eca023c5ff0562009c1a2800916e606240c7893d007a2bd445486af06fd00be31d95ea804f011cc1382cf0096590402e9641008e609c2ff82cf04aa1a14013802f00122dcc6ef8389052e0e0c0fe404baf76011e1589133007b00240f182a70089009613582b1004900d62a88048804b0024152803d012209ac02580350d66011c01e96e900aa002400180590656064c7c88ffb1e1645b402888d101ce0334abc912d004a07bc37f821121a21d6488282d700c10166004804b008e00d401e826b0d66000c35891672ba225b40ae805900a25a140d040598d0a0cdc0b040519f223fec0d58e7a807b012c01a86b3008e09ac01e805b01ae06048b3403d809600d4359864d0d0a002406a87d2806b011c02c803d229a60fc16a8e49258e4d7c9e8929502f2042c326832904d61934b208035005e322cb4a83892c9900f602c8055008e09ac3268685001202ec011828d02f205d4a38945f2dfa17f4b53844f0896020401c803d2c8200bc13b805104ce0e240fe833908cd00f60408179001217a4198818d065e205c57a84990b860acc33985430aee0edc30381f90fea4fe4139402380465bf4069807d0079008e09d813d00fa008a02cc26b0d0a002402c96392a76039c04f850d0bfa53942998039032616c49a9834280b3011c025864d0012036c0018091062605e40ba8189030a59049a9849900a200bc19d8383070a0dac2db972904321b02023c0090002012c02380090bd2016435985510a0201acbad870f13ad01ae38789c480b3011c02580090bd2193402c86af046203bc2a8863b0a02271202cc0090106610400f975b049e271202ac0010011012e135819d00110106064809480570d3c0a8400b80da046a004c009001603f40154035ac825d8411a83af02ea017200cc50100b1003e15e827a801300ac0058501008211dc01a815f0eaa1f6402c8a290d021954136800f00be143405884c9144204b49af84d70a8e229432496950c0614e430583950756546cb2685430dd627244db81450011003e015800b0a02010402c8a29006a4e5400c89ef278e003a00cc0410056002c280801900b228a41a789b70c3a003a00cc02b0016057c41280350eaa140423b804b011e15bc514865504da01fc00c85ff144226dc1018649045e27bc9fd85a11391012eb7e806b14510106507804113de00ac005846f121627f402a8a1b0c72164c1364041941e0104136802b00161404237867712161a444fe8819102601549a78a1b09ce2a7c0b4897713910106015808b2a09002e059800b0222002c05980af002705f439f400b816602bc1368041001609ac1a8804b002601cc5078019014a5e4451040738026002c13682c1015e501c0dd875f0ec64a243a787190ed2) (q (ReplayFast.packedGroup 5 0x10d457b824704c61fca00ec027001e043c00e4021804e003c0068a8e803b009c0078b6d004e003c014802d023e0074598802100250076015801d01a100b6013800f17b600ac0688813269e599c0b4802f057a00b2017c027001e2f6c01580d1097618ec016cb31068a533401982368057009c18c8019001100a6013800f086a1a42013c009000a034400981ff008900960978fb2801f0024000800f004a18ec52482291619009629d800f80121a7c00780df267a2094939869f00d2009400680ca804b0d1406593c701a1007e23c9228802f004c32680170012001400f8055004a2dcc0138b5716161a645aa4027804e042458840278b8e18eca55864102d61fdc5b783f1300a6262012c00900aa007c00b864d0026009401c802701ea090c2bb85850b5a00540d19314804f0d0400288132512009c40d87bb0b8e19341228604804f167c2f38b551a3e2c3a012c0170e19007e00f80090c9a004c29882bb004a088400a4025800a076200fc009002600140ec801f03ad005ec65802500120014009801702be1dac4728014802f2d5c0ff8016804b004c004800503b2007cc6581d6803f015c00a401b83762b12008c0e1021d000e0018068801b065415380850026001c002922d291200349e88179006e53240c7818d0312424470c807505d247b40dc803101d20314a3e960b2d2e5d04067911508b643a400881c52b390036003922d29121a1400688110026006c33a84d702764e7c04c401b802648b4bd280f30132508c09d400d802648b400680530c06031404c401980d20132009c009003e0014034801b00aa007c0028013139a18ec6e788190e8e2784aaa81d510361eec020849f054e287c0429269245a2804a448ad90a96622a009c01f000a01a400d8055004a18ec00c89c50472004a012c01b003e001403485e50b8e58944988813249e4cf411c89d4803f015400f89bd0036273c0178040803f010400d824b003e00944f097f525e618e49ca8a1f103e1fcc2808505143203b4500402580361ddc41280250c1e491a012c01b0eee20945c788132512186a00fc00900020c640268b730c9a0a9c0808023227a44ec28c913f2272414435993a93082007a011d22d04824e7c3b2401f803614040558853138a010c6e7860d14250076342807a803700240e08049000203fcbc08040801f01a401b400b81f60c2c0eb400580160ac4004800500162dcc9169385273e0d3c410400b801e1c3c005800f007a02140be86b300dd002e007817d000a1934004834f0bfe504408d8079001648f400d8135010e271c402400f801e007c1a780050012007401682a701b2083c04d82131f69) (ReplayFast.packedGroup 4 0x240008003000e001400a8013267a03dc185943e800f08ac0014005800608ac02240038002001c0018005002e0b040098221008900160038003000a002c00b82c100260034185800f002206ec0fd4011802e004c16082210159003e00b801324f205a400d400d844203da001c007000a0034026800301250036022804d0007040415380030c9a008c0db4007800e0016002800f00d20034022400f800a01a40068120800f01a4003400b8032193400580110072632c000886b08c2049c12196530ce2003c3598821003e46ca007c2330e49002e008800f03ae07dc00e8cfb02760004009800b12da250c0dd8f58803b075c0fb801303321a0432687d3004a3f2c3598fcc801f004400e81b5001e10e4009401d802e003c00e815902da004a00ec00f0b924ceca22401180020044010850d003a009c452401d8a1a0072013c01312da33ec4a183cd0a7e053a010c02108c2004c00881bb039e000423b8b732dd248a4226918280430044230801d8d02467c31b84c88023005c05e830b002606ec00785c931b6056421c800101f5003e0088013003a03440078131002e0b04004822101950076008800f000a04c2008c009004e00440348020802300ac068801d02fa009c0078345058e604ca488011151e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37956 : (runProg 6 (evenMask 217) (s37956,get4 s37956 0) p37956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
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
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h40 h47 h48 h64 h78 h79 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37956 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7345,(R u1 Z4 1)⟩,⟨Z932,(R Z5001 u79 79),(R (R Z7822 u40 40) u64 64),Z932⟩,⟨Z1924,(R Z5803 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2848 117),(R Z6830 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4142 u86 86),(R (R Z7452 u30 30) u64 64),(R u68 Z170 68)⟩,⟨Z1158,(R Z5127 u86 86),Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6130 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6984,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4352 u91 91),(R Z7568 u30 30),(R u1 Z398 1)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨(R u48 Z2351 48),(R Z6410 u30 30),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,(R Z7109 u31 31),Z3420,Z3420⟩⟩,⟨⟨Z645,(R Z4696 u120 120),(R Z7689 u30 30),Z645⟩,⟨(R Z1738 u42 42),(R (R Z5484 u91 91) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2679,(R (R Z6662 u40 40) u47 47),Z2679,Z2679⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7394 u64 64) u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R (R Z5047 u79 79) u120 120),(R (R Z7843 u47 47) u110 110),(R u4 Z978 4)⟩,⟨Z1969,(R Z5871 u120 120),Z1969,Z1969⟩,⟨(R u57 Z2928 57),(R Z6869 u40 40),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4182 u86 86),Z7472,(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R Z5164 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2209,Z6206,Z2209,Z2209⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7015 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4414,(R (R Z7631 u47 47) u64 64),(R u78 Z472 78)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5334,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),Z6486,(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3491,(R (R Z7136 u30 30) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4913 u79 79) u86 86),(R Z7721 u40 40),(R (R u78 Z703 78) u110 110)⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨(R u53 Z2731 53),(R Z6725 u40 40),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3722,(R Z7245 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4065 u79 79),(R Z7413 u30 30),Z88⟩,⟨(R u68 Z1015 68),(R Z5071 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2010,(R Z6014 u110 110),Z2010,Z2010⟩,⟨(R u57 Z3010 57),Z6906,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z303,Z4236,Z7499,Z303⟩,⟨(R u57 Z1248 57),Z5194,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R Z6292 u64 64),Z2234,Z2234⟩,⟨Z3263,(R Z7047 u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z548 4),Z4524,(R Z7650 u30 30),(R u4 Z548 4)⟩,⟨Z1498,Z5395,Z1498,Z1498⟩,⟨Z2585,(R Z6537 u30 30),Z2585,Z2585⟩,⟨Z3550,(R Z7166 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4941 u79 79),(R (R Z7753 u30 30) u64 64),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1827 4),Z5572,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),Z6762,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3760,(R Z7272 u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4113 u79 79),(R Z7433 u64 64),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5093 u86 86) u91 91),Z1088,Z1088⟩,⟨(R (R Z2077 u112 112) u120 120),Z6082,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u124 Z3087 124),(R Z6945 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4298 u120 120),(R (R Z7522 u30 30) u31 31),(R u4 Z346 4)⟩,⟨(R Z1314 u30 30),Z5226,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2295,(R Z6346 u64 64),Z2295,Z2295⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z587 68),Z4628,(R Z7672 u64 64),(R u68 Z587 68)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5430 u91 91),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2645,(R (R Z6578 u31 31) u40 40),Z2645,Z2645⟩,⟨Z3594,Z7195,Z3594,Z3594⟩⟩,⟨⟨Z887,(R (R Z4965 u79 79) u91 91),(R (R (R Z7784 u31 31) u40 40) u47 47),Z887⟩,⟨(R u53 Z1874 53),Z5696,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z6795,Z2806,Z2806⟩,⟨Z3792,(R Z7303 u110 110),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R Z7352 u64 64),(R u1 Z11 1)⟩,⟨Z941,(R Z5010 u79 79),(R (R Z7831 u47 47) u64 64),Z941⟩,⟨Z1942,Z5823,Z1942,Z1942⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6836 u47 47),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4156 u86 86),(R Z7456 u31 31),(R u68 Z174 68)⟩,⟨Z1165,(R Z5133 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2164 106),(R Z6158 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3175,Z6990,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z422 65),(R Z4364 u91 91),(R Z7577 u64 64),(R u65 Z422 65)⟩,⟨Z1394,(R Z5309 u120 120),Z1394,Z1394⟩,⟨Z2439,(R Z6438 u47 47),Z2439,Z2439⟩,⟨Z3427,(R Z7114 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z681 78),(R Z4716 u120 120),(R (R Z7699 u31 31) u40 40),(R u78 Z681 78)⟩,⟨(R u106 Z1746 106),(R (R Z5495 u91 91) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2701 124),Z6682,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3649,Z7231,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7399,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R Z5053 u79 79) u120 120),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u4 Z986 4)⟩,⟨(R Z1975 u110 110),Z5962,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2938 121),(R (R Z6873 u40 40) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,Z4190,(R (R Z7476 u40 40) u47 47),Z228⟩,⟨(R u32 Z1200 32),(R Z5170 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2215 u47 47),(R Z6222 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7024 u40 40) u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u106 Z482 106),Z4472,(R Z7637 u40 40),(R u106 Z482 106)⟩,⟨Z1475,Z5354,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩,⟨⟨Z710,(R (R Z4919 u79 79) u86 86),(R (R Z7729 u64 64) u110 110),Z710⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z6734,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R (R Z7251 u30 30) u40 40),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4076 u79 79),(R Z7417 u40 40),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5076 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2014,Z6030,Z2014,Z2014⟩,⟨(R u57 Z3014 57),(R Z6914 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z317,Z4248,Z7504,Z317⟩,⟨(R u121 Z1270 121),Z5202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6306,Z2238,Z2238⟩,⟨Z3319,(R Z7052 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),Z4552,(R (R Z7654 u31 31) u40 40),(R u4 Z557 4)⟩,⟨(R u78 Z1536 78),Z5407,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2605,(R (R Z6545 u30 30) u40 40),Z2605,Z2605⟩,⟨Z3568,(R (R Z7171 u47 47) u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4948 u79 79) u120 120),(R (R Z7757 u30 30) u40 40),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R Z5577 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z6781,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3764,(R (R Z7279 u40 40) u110 110),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4118 u79 79),Z7437,(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z5098 u86 86) u91 91) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6097 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 Z3097 124),Z6957,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4309,(R (R Z7538 u31 31) u64 64),(R u68 Z366 68)⟩,⟨Z1319,(R Z5231 u120 120),Z1319,Z1319⟩,⟨(R Z2319 u47 47),Z6358,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3375,Z7083,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4636 u120 120),(R Z7676 u40 40),Z599⟩,⟨(R u1 Z1663 1),(R (R Z5450 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6594 u31 31),Z2658,Z2658⟩,⟨Z3614,(R Z7199 u47 47),Z3614,Z3614⟩⟩,⟨⟨Z892,(R Z4971 u79 79),(R (R (R Z7791 u31 31) u47 47) u110 110),Z892⟩,⟨(R u53 Z1887 53),(R Z5704 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2810 53),Z6816,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,Z7318,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R (R Z7366 u31 31) u110 110),(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R Z5027 u79 79),(R Z7835 u40 40),(R Z964 u91 91)⟩,⟨(R Z1948 u40 40),(R Z5833 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2916 57),(R Z6846 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4160 u86 86),(R (R Z7460 u31 31) u64 64),(R u1 Z186 1)⟩,⟨Z1172,(R Z5140 u86 86),Z1172,Z1172⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6170,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z6997 u30 30) u110 110),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4388,(R (R Z7599 u31 31) u40 40),(R u65 Z430 65)⟩,⟨(R Z1418 u60 60),(R Z5319 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6453 u30 30),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3445,(R Z7119 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z689 78),Z4732,(R Z7706 u40 40),(R u78 Z689 78)⟩,⟨(R u106 Z1755 106),(R Z5502 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2721 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R Z7235 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4049 u79 79) u86 86),Z7403,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5059 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5978,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4198,Z7481,(R Z254 u14 14)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5181 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2221,Z6234,Z2221,Z2221⟩,⟨Z3246,(R (R Z7031 u47 47) u110 110),Z3246,Z3246⟩⟩,⟨⟨Z514,Z4490,(R Z7642 u64 64),Z514⟩,⟨Z1481,Z5362,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6510 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,(R Z7157 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R Z4923 u79 79),(R (R Z7733 u30 30) u31 31),(R (R Z730 u31 31) u47 47)⟩,⟨Z1808,(R Z5555 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2741 117),Z6746,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R (R Z7256 u30 30) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4090 u79 79),(R Z7424 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5082 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6932,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z330,Z4258,(R Z7509 u47 47),Z330⟩,⟨(R Z1282 u91 91),Z5207,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,(R Z6316 u31 31),Z2242,Z2242⟩,⟨Z3331,Z7069,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),Z4604,(R (R Z7659 u31 31) u64 64),(R u4 Z564 4)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5414 u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R Z2611 u122 122),(R (R Z6557 u30 30) u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3577,(R Z7187 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4954 u79 79) u91 91),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R Z5583 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z6785,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,(R Z7286 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4125 u86 86),Z7442,(R u68 Z162 68)⟩,⟨Z1141,(R Z5104 u86 86),Z1141,Z1141⟩,⟨(R u57 Z2097 57),Z6102,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z6973 u31 31),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4314 u91 91),(R Z7551 u64 64),(R u68 Z373 68)⟩,⟨Z1328,Z5250,Z1328,Z1328⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩,⟨⟨(R Z620 u14 14),Z4676,(R Z7681 u64 64),(R Z620 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5458 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6630 u40 40),Z2662,Z2662⟩,⟨Z3619,(R Z7206 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R Z913 u86 86),(R Z4977 u79 79),(R Z7802 u64 64),(R Z913 u86 86)⟩,⟨(R u117 Z1903 117),(R Z5743 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),Z6821,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3808,(R Z7333 u30 30),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R Z7371 u40 40),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z5035 u79 79),(R (R (R Z7839 u40 40) u64 64) u110 110),(R Z969 u91 91)⟩,⟨Z1957,(R Z5858 u120 120),Z1957,Z1957⟩,⟨(R u57 Z2921 57),(R (R Z6855 u31 31) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4168 u86 86),Z7466,(R u65 Z207 65)⟩,⟨Z1179,(R Z5157 u86 86),Z1179,Z1179⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6186,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R Z3206 u122 122),(R (R Z7003 u31 31) u40 40),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4402,(R (R Z7620 u40 40) u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨Z1447,(R Z5325 u91 91),Z1447,Z1447⟩,⟨(R u48 Z2467 48),Z6474,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,Z7126,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4907 u79 79) u86 86),Z7716,(R u78 Z699 78)⟩,⟨Z1777,Z5524,Z1777,Z1777⟩,⟨(R u53 Z2725 53),Z6716,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,(R Z7239 u31 31),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4058 u79 79),(R Z7407 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5065 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2005,(R Z5994 u31 31),Z2005,Z2005⟩,⟨(R u57 Z2951 57),Z6899,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4222,(R Z7486 u47 47),(R Z277 u86 86)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5186 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2228,(R Z6282 u47 47),Z2228,Z2228⟩,⟨Z3257,(R Z7036 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R Z543 u91 91),Z4506,(R (R Z7646 u30 30) u40 40),(R Z543 u91 91)⟩,⟨Z1490,(R Z5386 u120 120),Z1490,Z1490⟩,⟨Z2576,(R Z6522 u47 47),Z2576,Z2576⟩,⟨Z3534,(R Z7161 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R u32 Z766 32),(R Z4935 u79 79),(R (R Z7739 u30 30) u31 31),(R u32 Z766 32)⟩,⟨Z1816,Z5561,Z1816,Z1816⟩,⟨(R u117 Z2747 117),Z6753,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R Z7263 u31 31),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4104 u79 79),Z7429,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),(R Z5087 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,(R Z6061 u30 30),Z2027,Z2027⟩,⟨(R u124 Z3083 124),Z6938,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4270,(R Z7513 u31 31),(R u4 Z335 4)⟩,⟨Z1303,(R (R Z5218 u91 91) u120 120),Z1303,Z1303⟩,⟨(R u124 Z2276 124),Z6330,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3351,(R Z7073 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z580 68),Z4616,(R Z7666 u64 64),(R u68 Z580 68)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5425 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2633,(R (R Z6566 u30 30) u64 64),Z2633,Z2633⟩,⟨Z3586,Z7191,Z3586,Z3586⟩⟩,⟨⟨Z877,(R (R Z4960 u79 79) u91 91),(R (R Z7776 u31 31) u40 40),Z877⟩,⟨(R u68 Z1862 68),(R Z5683 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),(R Z6790 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3786,(R (R Z7291 u47 47) u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4132 u86 86) u91 91),(R (R Z7447 u30 30) u40 40),(R u68 Z166 68)⟩,⟨(R Z1153 u31 31),(R Z5110 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6118,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6978 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z384,(R Z4334 u91 91),(R (R Z7556 u40 40) u64 64),Z384⟩,⟨(R Z1338 u122 122),(R Z5264 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2345 u110 110),(R Z6398 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,(R Z7094 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z633 78),Z4688,(R Z7685 u47 47),(R u78 Z633 78)⟩,⟨Z1724,(R (R Z5477 u91 91) u120 120),Z1724,Z1724⟩,⟨Z2667,Z6646,Z2667,Z2667⟩,⟨Z3635,Z7215,Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z4994 u79 79),(R Z7818 u40 40),Z917⟩,⟨(R u117 Z1911 117),Z5790,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2844 117),(R Z6825 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3828,(R Z7339 u110 110),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R Z7347 u40 40),(R u1 Z8 1)⟩,⟨Z935,(R Z5003 u79 79),(R Z7826 u64 64),Z935⟩,⟨Z1929,(R Z5807 u120 120),Z1929,Z1929⟩,⟨(R Z2857 u120 120),Z6831,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4144 u86 86),(R Z7453 u31 31),(R u68 Z171 68)⟩,⟨Z1160,(R Z5129 u86 86),Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6986 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4354 u91 91) u120 120),(R Z7572 u40 40),(R u65 Z415 65)⟩,⟨(R Z1363 u31 31),Z5302,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2356,(R Z6414 u31 31),Z2356,Z2356⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u79 79),Z4704,(R (R Z7691 u30 30) u40 40),(R Z651 u79 79)⟩,⟨(R u106 Z1740 106),(R Z5486 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2690 u60 60),(R Z6666 u40 40),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3644,(R Z7228 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R (R Z7396 u47 47) u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R Z5049 u79 79),(R (R Z7845 u64 64) u110 110),(R u4 Z980 4)⟩,⟨(R Z1971 u110 110),(R Z5914 u30 30),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z6870 u40 40) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4184 u86 86),(R Z7473 u64 64),(R u65 Z218 65)⟩,⟨Z1186,(R Z5166 u86 86),Z1186,Z1186⟩,⟨(R Z2210 u47 47),(R Z6210 u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7021 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4416,(R Z7633 u30 30),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1472 u30 30),Z5335,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),(R Z6489 u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3493,(R (R Z7139 u31 31) u40 40),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4915 u79 79) u86 86),(R (R Z7722 u40 40) u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨Z1790,Z5537,Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z6728 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3725,Z7246,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4067 u79 79),(R Z7414 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5072 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2011,(R Z6018 u47 47),Z2011,Z2011⟩,⟨(R u57 Z3011 57),(R Z6908 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z304,(R Z4238 u120 120),Z7501,Z304⟩,⟨(R u57 Z1253 57),Z5197,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2235,Z6294,Z2235,Z2235⟩,⟨(R u124 Z3291 124),Z7048,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4536,(R (R Z7651 u30 30) u64 64),(R u4 Z551 4)⟩,⟨Z1499,Z5396,Z1499,Z1499⟩,⟨Z2598,(R Z6538 u30 30),Z2598,Z2598⟩,⟨Z3563,(R Z7168 u110 110),Z3563,Z3563⟩⟩,⟨⟨Z811,(R Z4943 u79 79),(R (R Z7754 u30 30) u40 40),Z811⟩,⟨(R u4 Z1828 4),(R Z5573 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z6764,Z2753,Z2753⟩,⟨Z3761,(R Z7275 u47 47),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4114 u79 79),(R Z7434 u30 30),(R u4 Z155 4)⟩,⟨(R Z1098 u30 30),(R (R Z5094 u86 86) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2078 u112 112),(R Z6086 u110 110),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 Z3088 124),Z6947,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4300 u120 120),(R (R Z7525 u30 30) u40 40),(R u4 Z351 4)⟩,⟨Z1315,Z5227,Z1315,Z1315⟩,⟨Z2304,(R Z6348 u64 64),Z2304,Z2304⟩,⟨Z3359,(R Z7079 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z589 68),Z4630,(R Z7673 u40 40),(R u68 Z589 68)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5445 u91 91),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2647,(R Z6582 u31 31),Z2647,Z2647⟩,⟨Z3595,(R Z7196 u40 40),Z3595,Z3595⟩⟩,⟨⟨Z888,(R Z4967 u79 79),(R (R Z7785 u31 31) u40 40),Z888⟩,⟨(R u53 Z1879 53),Z5697,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z6798,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3793,(R Z7304 u47 47),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R (R Z7353 u30 30) u31 31),(R u1 Z12 1)⟩,⟨Z944,(R Z5011 u79 79),(R Z7832 u64 64),Z944⟩,⟨Z1944,(R Z5824 u120 120),Z1944,Z1944⟩,⟨(R (R Z2884 u40 40) u64 64),Z6837,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z175,(R Z4157 u86 86),(R (R Z7457 u31 31) u110 110),Z175⟩,⟨Z1166,(R (R Z5134 u86 86) u120 120),Z1166,Z1166⟩,⟨(R u106 Z2166 106),Z6162,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3179 u64 64),(R Z6991 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4366 u91 91),Z7586,(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),(R Z5313 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2441,Z6442,Z2441,Z2441⟩,⟨Z3428,(R Z7115 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z683 78),(R Z4718 u120 120),(R (R Z7701 u31 31) u110 110),(R u78 Z683 78)⟩,⟨(R u106 Z1749 106),(R Z5497 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2706 124),(R Z6686 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3651,(R Z7232 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7400,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z5056 u79 79),(R (R Z7852 u47 47) u64 64),(R u4 Z987 4)⟩,⟨(R Z1976 u110 110),Z5966,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2939 121),Z6876,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4192,(R Z7477 u40 40),(R Z249 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5171 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2216,(R Z6224 u47 47),Z2216,Z2216⟩,⟨Z3243,(R (R Z7026 u40 40) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4478,(R Z7639 u110 110),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1476,Z5355,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6493 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3501,(R Z7151 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z716,(R (R Z4920 u79 79) u86 86),(R Z7730 u47 47),Z716⟩,⟨Z1802,Z5551,Z1802,Z1802⟩,⟨(R u117 Z2738 117),Z6736,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3730,(R (R Z7253 u30 30) u110 110),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4080 u79 79),Z7421,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5077 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2018,Z6034,Z2018,Z2018⟩,⟨(R u57 Z3015 57),(R Z6916 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z323,Z4250,(R Z7506 u40 40),Z323⟩,⟨(R u121 Z1271 121),Z5203,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R Z6309 u30 30),Z2239,Z2239⟩,⟨Z3321,(R Z7062 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z560 4),Z4590,(R (R Z7656 u31 31) u110 110),(R u4 Z560 4)⟩,⟨(R u78 Z1545 78),(R Z5408 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2607 u122 122),(R (R Z6546 u30 30) u40 40),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3570,(R Z7172 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R Z4950 u79 79),(R (R (R Z7758 u30 30) u40 40) u64 64),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5579,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),Z6782,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R (R Z7280 u40 40) u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4120 u79 79),(R Z7438 u40 40),(R u68 Z159 68)⟩,⟨Z1129,(R (R Z5100 u86 86) u91 91),Z1129,Z1129⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6098 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3098 124),(R Z6958 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4310,(R Z7540 u40 40),(R u68 Z367 68)⟩,⟨Z1322,Z5233,Z1322,Z1322⟩,⟨Z2320,(R Z6361 u30 30),Z2320,Z2320⟩,⟨Z3376,Z7084,Z3376,Z3376⟩⟩,⟨⟨Z615,Z4642,(R (R Z7677 u40 40) u64 64),Z615⟩,⟨(R u65 Z1689 65),(R Z5452 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z6596 u31 31),Z2659,Z2659⟩,⟨Z3615,Z7200,Z3615,Z3615⟩⟩,⟨⟨Z899,(R Z4973 u79 79),(R (R (R Z7793 u31 31) u64 64) u110 110),Z899⟩,⟨(R u53 Z1888 53),Z5707,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2817 53),Z6818,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R Z7319 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R (R Z7367 u31 31) u47 47),(R u1 Z18 1)⟩,⟨Z966,(R Z5030 u79 79),(R (R Z7836 u40 40) u64 64),Z966⟩,⟨Z1949,(R Z5834 u120 120),Z1949,Z1949⟩,⟨(R u57 Z2917 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4165 u86 86),Z7461,(R u1 Z192 1)⟩,⟨Z1176,(R Z5142 u86 86),Z1176,Z1176⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6174,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3183 u30 30),(R Z6999 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R (R Z7602 u31 31) u47 47),(R u65 Z431 65)⟩,⟨(R u124 Z1435 124),(R Z5321 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6454 u30 30),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3446,Z7120,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4904 u79 79) u86 86),Z7710,(R u78 Z690 78)⟩,⟨Z1761,(R (R Z5504 u91 91) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2722 53),(R Z6702 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3680,Z7236,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4051 u79 79) u86 86),Z7404,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5061 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5982,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u121 Z2943 121),(R Z6883 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z256 78),Z4200,(R Z7482 u64 64),(R u78 Z256 78)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5182 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2222,(R Z6253 u30 30),Z2222,Z2222⟩,⟨Z3247,(R (R Z7033 u64 64) u110 110),Z3247,Z3247⟩⟩,⟨⟨Z515,Z4496,(R (R Z7643 u30 30) u31 31),Z515⟩,⟨Z1484,Z5368,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6512 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,(R Z7158 u40 40),Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z4926 u79 79),(R (R (R Z7735 u30 30) u31 31) u40 40),Z758⟩,⟨Z1813,Z5557,Z1813,Z1813⟩,⟨(R u117 Z2742 117),(R Z6747 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R (R Z7259 u31 31) u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4091 u79 79),(R Z7425 u31 31),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z5083 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,Z6050,Z2024,Z2024⟩,⟨(R u121 Z3036 121),Z6934,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4260,Z7510,(R Z332 u79 79)⟩,⟨Z1288,(R Z5208 u91 91),Z1288,Z1288⟩,⟨(R u48 Z2247 48),Z6318,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3337,Z7070,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z566 4),(R Z4606 u120 120),Z7660,(R u4 Z566 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5419 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,(R Z6561 u30 30),Z2613,Z2613⟩,⟨Z3578,Z7188,Z3578,Z3578⟩⟩,⟨⟨Z859,(R (R Z4955 u79 79) u91 91),(R (R (R Z7765 u30 30) u64 64) u110 110),Z859⟩,⟨(R u68 Z1857 68),(R Z5676 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z6786,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3782,(R (R Z7287 u47 47) u110 110),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4126 u86 86),(R Z7443 u64 64),(R u68 Z163 68)⟩,⟨(R Z1150 u31 31),(R Z5106 u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u57 Z2099 57),Z6106,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6974,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4316 u91 91),(R Z7552 u40 40),(R u68 Z377 68)⟩,⟨Z1331,(R Z5254 u120 120),Z1331,Z1331⟩,⟨Z2336,(R Z6378 u40 40),Z2336,Z2336⟩,⟨Z3385,(R Z7091 u110 110),Z3385,Z3385⟩⟩,⟨⟨(R Z621 u14 14),(R Z4678 u120 120),(R (R Z7682 u47 47) u110 110),(R Z621 u14 14)⟩,⟨Z1706,(R Z5459 u91 91),Z1706,Z1706⟩,⟨Z2663,Z6634,Z2663,Z2663⟩,⟨Z3620,(R Z7209 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z914,(R Z4978 u79 79),(R (R Z7805 u40 40) u47 47),Z914⟩,⟨(R u117 Z1905 117),Z5746,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),Z6822,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3823,(R Z7334 u31 31),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R (R Z7384 u40 40) u110 110),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5043 u79 79) u120 120),(R (R Z7840 u40 40) u47 47),Z970⟩,⟨Z1962,(R Z5859 u120 120),Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R Z6862 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4172 u86 86),(R Z7467 u64 64),(R u65 Z208 65)⟩,⟨Z1180,(R Z5159 u86 86),Z1180,Z1180⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7005 u31 31) u110 110),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R Z464 u42 42),Z4404,(R (R Z7622 u40 40) u64 64),(R Z464 u42 42)⟩,⟨Z1464,(R Z5326 u91 91),Z1464,Z1464⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R Z6478 u110 110),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3467,(R Z7127 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4909 u79 79) u86 86),(R Z7717 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨Z1782,Z5527,Z1782,Z1782⟩,⟨(R u53 Z2726 53),Z6719,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3686,Z7240,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4060 u79 79),Z7409,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5067 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,Z6002,Z2007,Z2007⟩,⟨(R u57 Z2953 57),(R Z6900 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z281,Z4224,(R (R Z7487 u47 47) u64 64),Z281⟩,⟨Z1235,(R (R Z5188 u86 86) u120 120),Z1235,Z1235⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨Z3258,Z7038,Z3258,Z3258⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4508,(R Z7647 u30 30),(R (R Z544 u79 79) u91 91)⟩,⟨Z1495,Z5389,Z1495,Z1495⟩,⟨Z2581,Z6526,Z2581,Z2581⟩,⟨Z3536,(R (R Z7162 u40 40) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R (R Z4937 u79 79) u91 91),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1817,(R Z5562 u120 120),Z1817,Z1817⟩,⟨(R u117 Z2748 117),Z6757,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R (R Z7264 u31 31) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4105 u79 79) u120 120),(R Z7430 u110 110),(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),(R (R Z5088 u86 86) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R u124 Z3084 124),(R Z6940 u40 40),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4284,Z7515,(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),(R Z5220 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2278 124),(R Z6334 u110 110),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),Z4618,(R Z7667 u40 40),(R u68 Z581 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5426 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2634,(R (R Z6568 u30 30) u64 64),Z2634,Z2634⟩,⟨Z3589,(R Z7192 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z879,(R (R Z4961 u79 79) u91 91),(R (R Z7781 u31 31) u64 64),Z879⟩,⟨(R u68 Z1863 68),Z5686,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),Z6791,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3787,(R Z7292 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4133 u86 86),(R (R Z7449 u30 30) u110 110),(R u68 Z167 68)⟩,⟨(R Z1154 u31 31),(R (R Z5111 u86 86) u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6122,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6979 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z387,(R Z4338 u91 91),(R Z7560 u64 64),Z387⟩,⟨(R Z1339 u122 122),(R Z5281 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2346 u110 110),Z6402,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3415,Z7102,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z634 78),Z4690,(R (R Z7686 u47 47) u64 64),(R u78 Z634 78)⟩,⟨(R Z1734 u42 42),(R Z5479 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2669,(R Z6650 u64 64),Z2669,Z2669⟩,⟨Z3637,Z7220,Z3637,Z3637⟩⟩,⟨⟨Z922,(R Z4996 u79 79),(R (R Z7819 u40 40) u110 110),Z922⟩,⟨(R u117 Z1913 117),(R Z5792 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2845 117),(R Z6826 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3829,(R Z7340 u47 47),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R Z7350 u47 47),(R u1 Z9 1)⟩,⟨Z938,(R Z5004 u79 79),(R (R Z7827 u47 47) u110 110),Z938⟩,⟨Z1931,(R Z5812 u120 120),Z1931,Z1931⟩,⟨(R (R Z2880 u40 40) u64 64),Z6832,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4148 u86 86),(R Z7454 u31 31),(R u68 Z172 68)⟩,⟨Z1161,(R Z5130 u86 86),Z1161,Z1161⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6988 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4356 u91 91) u120 120),(R Z7575 u47 47),(R u65 Z418 65)⟩,⟨(R Z1364 u31 31),(R Z5303 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u48 Z2362 48),Z6422,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R Z7112 u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z679 78),Z4708,(R Z7695 u30 30),(R u78 Z679 78)⟩,⟨(R u106 Z1743 106),(R Z5487 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2694 124),(R (R Z6670 u40 40) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3645,(R Z7229 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7397 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z5050 u79 79),(R (R Z7847 u47 47) u64 64),(R u4 Z982 4)⟩,⟨(R Z1972 u110 110),Z5954,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2936 121),(R (R Z6871 u40 40) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4186 u86 86),(R Z7474 u40 40),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),(R Z5167 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2211 u47 47),Z6214,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7022 u40 40),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4418,(R Z7634 u31 31),(R u106 Z476 106)⟩,⟨(R Z1473 u31 31),(R Z5336 u120 120),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R (R Z7141 u31 31) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z706,(R (R Z4916 u79 79) u86 86),(R Z7726 u64 64),Z706⟩,⟨Z1791,(R Z5538 u120 120),Z1791,Z1791⟩,⟨(R u53 Z2735 53),(R Z6730 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R Z7247 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4068 u79 79),Z7415,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R (R Z5073 u86 86) u91 91),Z1018,Z1018⟩,⟨Z2012,Z6022,Z2012,Z2012⟩,⟨(R u57 Z3012 57),Z6909,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z306,(R Z4240 u120 120),(R Z7502 u30 30),Z306⟩,⟨(R u57 Z1254 57),Z5199,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2236,Z6298,Z2236,Z2236⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7050 u47 47),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4540 u120 120),(R Z7652 u31 31),(R u4 Z554 4)⟩,⟨(R u78 Z1532 78),Z5403,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2599,(R Z6541 u30 30),Z2599,Z2599⟩,⟨Z3564,(R (R Z7169 u64 64) u110 110),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R Z4944 u79 79),(R (R (R Z7755 u30 30) u40 40) u110 110),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5575,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z6767,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3762,(R Z7277 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4115 u79 79),(R Z7435 u31 31),(R u4 Z156 4)⟩,⟨Z1099,(R (R Z5096 u86 86) u91 91),Z1099,Z1099⟩,⟨(R Z2079 u120 120),(R Z6090 u47 47),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u124 Z3095 124),Z6954,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4306,(R (R Z7527 u30 30) u110 110),(R u68 Z361 68)⟩,⟨Z1316,Z5229,Z1316,Z1316⟩,⟨(R Z2316 u47 47),Z6350,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3372,Z7080,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z590 68),Z4632,(R (R Z7674 u40 40) u110 110),(R u68 Z590 68)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5446 u91 91),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2648,(R (R Z6590 u31 31) u47 47),Z2648,Z2648⟩,⟨Z3596,Z7197,Z3596,Z3596⟩⟩,⟨⟨Z889,(R Z4968 u79 79),(R (R (R Z7786 u31 31) u40 40) u64 64),Z889⟩,⟨(R u53 Z1883 53),(R Z5698 u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2808 53),(R Z6800 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3794,(R Z7306 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R (R Z7361 u30 30) u64 64),(R u1 Z13 1)⟩,⟨Z950,(R Z5023 u79 79),(R (R Z7833 u40 40) u110 110),Z950⟩,⟨(R Z1945 u40 40),Z5827,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6838 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4158 u86 86),(R (R Z7458 u31 31) u47 47),(R u1 Z176 1)⟩,⟨Z1167,(R Z5136 u86 86),Z1167,Z1167⟩,⟨(R u106 Z2171 106),Z6164,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6992 u30 30) u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4376,(R Z7595 u30 30),(R u65 Z427 65)⟩,⟨(R u32 Z1399 32),(R Z5315 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2444,(R Z6446 u64 64),Z2444,Z2444⟩,⟨Z3441,Z7116,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z684 78),(R Z4720 u120 120),(R Z7703 u31 31),(R u78 Z684 78)⟩,⟨Z1750,(R Z5498 u91 91),Z1750,Z1750⟩,⟨(R u124 Z2707 124),(R (R Z6690 u47 47) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3671,Z7233,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R Z7401 u30 30),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z5057 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨(R u121 Z2940 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4194 u91 91),(R (R Z7478 u40 40) u64 64),(R Z250 u14 14)⟩,⟨Z1205,(R Z5178 u86 86),Z1205,Z1205⟩,⟨Z2217,Z6226,Z2217,Z2217⟩,⟨Z3244,(R Z7028 u47 47),Z3244,Z3244⟩⟩,⟨⟨Z493,Z4482,(R Z7640 u47 47),Z493⟩,⟨Z1478,Z5357,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7153,Z3505,Z3505⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z4921 u79 79),(R (R Z7731 u47 47) u64 64),(R (R Z728 u31 31) u47 47)⟩,⟨Z1803,Z5553,Z1803,Z1803⟩,⟨(R u117 Z2739 117),(R Z6742 u40 40),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,(R (R Z7254 u30 30) u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4087 u79 79),(R Z7422 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5079 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2020,Z6038,Z2020,Z2020⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6920,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z328 u79 79),Z4252,Z7507,(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5204 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z6310 u30 30),Z2240,Z2240⟩,⟨Z3323,(R Z7067 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z561 4),Z4598,(R (R Z7657 u31 31) u47 47),(R u4 Z561 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5411,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2608 u122 122),(R Z6549 u30 30),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R Z4951 u79 79),(R (R Z7760 u30 30) u47 47),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z5580,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z6783 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R (R Z7282 u40 40) u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4122 u86 86),(R Z7440 u110 110),(R u68 Z160 68)⟩,⟨Z1130,(R (R Z5101 u86 86) u91 91),Z1130,Z1130⟩,⟨Z2083,(R Z6099 u64 64),Z2083,Z2083⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z6970 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4311,(R Z7545 u64 64),(R u68 Z371 68)⟩,⟨Z1325,Z5234,Z1325,Z1325⟩,⟨(R Z2321 u47 47),(R Z6362 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3378,Z7087,Z3378,Z3378⟩⟩,⟨⟨Z618,Z4644,(R Z7679 u47 47),Z618⟩,⟨(R u65 Z1692 65),(R Z5453 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,(R Z6618 u47 47),Z2660,Z2660⟩,⟨Z3616,(R Z7201 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z905,(R Z4974 u79 79),(R (R (R Z7795 u31 31) u47 47) u64 64),Z905⟩,⟨(R u53 Z1891 53),(R Z5728 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2818 53),(R Z6819 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,Z7330,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7368 u31 31),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R (R Z5032 u79 79) u120 120),(R (R (R Z7837 u40 40) u47 47) u110 110),(R Z967 u91 91)⟩,⟨Z1951,Z5837,Z1951,Z1951⟩,⟨(R u57 Z2918 57),(R (R Z6850 u31 31) u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4166 u86 86),(R Z7462 u40 40),(R u65 Z202 65)⟩,⟨Z1177,(R (R Z5144 u86 86) u120 120),Z1177,Z1177⟩,⟨(R (R u106 Z2186 106) u122 122),Z6178,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3199,(R (R Z7000 u30 30) u64 64),Z3199,Z3199⟩⟩,⟨⟨Z436,Z4398,(R (R Z7604 u31 31) u64 64),Z436⟩,⟨(R u124 Z1436 124),(R Z5322 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6456 u30 30),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3460,(R Z7122 u40 40),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4905 u79 79) u86 86),(R Z7711 u64 64),(R u78 Z692 78)⟩,⟨Z1765,(R (R Z5505 u91 91) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2723 53),(R (R Z6706 u47 47) u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3682,(R Z7237 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4052 u79 79) u86 86),(R Z7405 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5062 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),Z5986,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2944 121),Z6886,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4206,(R (R Z7483 u47 47) u110 110),(R u78 Z263 78)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5183 u86 86) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2224,Z6266,Z2224,Z2224⟩,⟨Z3254,(R Z7034 u47 47),Z3254,Z3254⟩⟩,⟨⟨Z517,(R Z4498 u120 120),(R Z7644 u30 30),Z517⟩,⟨Z1485,(R Z5369 u120 120),Z1485,Z1485⟩,⟨Z2560,Z6514,Z2560,Z2560⟩,⟨Z3530,(R (R Z7159 u40 40) u110 110),Z3530,Z3530⟩⟩,⟨⟨(R u32 Z764 32),(R Z4929 u79 79),(R (R Z7736 u30 30) u31 31),(R u32 Z764 32)⟩,⟨Z1814,Z5558,Z1814,Z1814⟩,⟨(R u117 Z2744 117),Z6749,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R (R Z7261 u31 31) u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4092 u79 79),Z7426,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R (R Z5084 u86 86) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2025,Z6054,Z2025,Z2025⟩,⟨(R u121 Z3037 121),Z6935,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4266,(R Z7511 u64 64),(R Z333 u79 79)⟩,⟨Z1290,(R Z5214 u91 91),Z1290,Z1290⟩,⟨(R (R Z2266 u42 42) u60 60),Z6322,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3339,Z7071,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z574 68),(R Z4608 u120 120),(R Z7661 u40 40),(R u68 Z574 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5420 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2623,(R Z6562 u30 30),Z2623,Z2623⟩,⟨Z3579,Z7189,Z3579,Z3579⟩⟩,⟨⟨Z864,(R (R Z4957 u79 79) u91 91),(R (R (R Z7767 u30 30) u47 47) u64 64),Z864⟩,⟨(R u68 Z1859 68),Z5678,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z6787 u40 40),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3783,(R (R Z7289 u64 64) u110 110),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4128 u86 86),(R (R Z7444 u30 30) u31 31),(R u68 Z164 68)⟩,⟨(R Z1151 u31 31),(R Z5107 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2102 57),Z6110,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z6976 u40 40),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4322 u91 91),(R (R Z7553 u40 40) u110 110),(R u68 Z378 68)⟩,⟨(R Z1336 u122 122),Z5256,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2342 u110 110),(R Z6386 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,(R Z7092 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z631 78),(R Z4680 u120 120),(R Z7683 u110 110),(R u78 Z631 78)⟩,⟨Z1712,(R (R Z5460 u91 91) u120 120),Z1712,Z1712⟩,⟨Z2665,(R Z6638 u110 110),Z2665,Z2665⟩,⟨Z3632,(R Z7212 u47 47),Z3632,Z3632⟩⟩,⟨⟨(R Z915 u86 86),(R Z4991 u79 79),(R (R Z7807 u40 40) u64 64),(R Z915 u86 86)⟩,⟨(R u117 Z1907 117),(R Z5748 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),(R Z6823 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3826,Z7335,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7386 u40 40),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z5045 u79 79),(R (R (R Z7841 u40 40) u47 47) u64 64),(R u4 Z973 4)⟩,⟨Z1963,(R Z5864 u120 120),Z1963,Z1963⟩,⟨(R u57 Z2926 57),Z6867,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4174 u86 86) u120 120),(R Z7468 u40 40),(R u65 Z212 65)⟩,⟨Z1181,(R (R Z5161 u86 86) u120 120),Z1181,Z1181⟩,⟨Z2198,(R Z6193 u30 30),Z2198,Z2198⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7006 u31 31) u47 47),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4406 u120 120),(R Z7626 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5328,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6481 u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3488,(R (R Z7131 u30 30) u40 40),Z3488,Z3488⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4910 u79 79) u86 86),(R (R Z7719 u40 40) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1787,(R Z5528 u120 120),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6720,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R Z7242 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4062 u79 79) u91 91),(R Z7410 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5068 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2008,(R Z6006 u40 40),Z2008,Z2008⟩,⟨(R u57 Z2955 57),Z6902,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z301,Z4230,(R Z7488 u64 64),Z301⟩,⟨(R u57 Z1239 57),(R (R Z5189 u86 86) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z6288,Z2232,Z2232⟩,⟨Z3259,Z7041,Z3259,Z3259⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4512,(R (R Z7648 u30 30) u110 110),(R (R Z545 u79 79) u91 91)⟩,⟨Z1496,Z5391,Z1496,Z1496⟩,⟨Z2582,(R Z6532 u64 64),Z2582,Z2582⟩,⟨Z3538,(R Z7164 u47 47),Z3538,Z3538⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4938 u79 79),(R (R Z7742 u30 30) u40 40),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R Z6758 u40 40),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3758,(R Z7266 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4107 u79 79) u120 120),(R Z7431 u47 47),(R u4 Z152 4)⟩,⟨(R Z1070 u86 86),(R (R Z5090 u86 86) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z6075,Z2029,Z2029⟩,⟨(R u124 Z3085 124),(R Z6942 u110 110),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4290,(R Z7516 u40 40),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),Z5223,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6338 u47 47),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),Z4620,Z7668,(R u68 Z583 68)⟩,⟨(R u32 Z1623 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,(R Z6570 u31 31),Z2635,Z2635⟩,⟨Z3591,(R Z7193 u31 31),Z3591,Z3591⟩⟩,⟨⟨Z882,(R (R (R Z4962 u79 79) u91 91) u120 120),(R (R Z7782 u31 31) u40 40),Z882⟩,⟨(R u68 Z1864 68),Z5693,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),(R Z6792 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3789,Z7295,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4134 u86 86),(R (R Z7450 u30 30) u47 47),(R u68 Z168 68)⟩,⟨(R Z1155 u31 31),(R Z5113 u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6126,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6980,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4340 u91 91),(R Z7566 u64 64),(R u1 Z389 1)⟩,⟨(R Z1340 u122 122),(R Z5288 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2347,Z6406,Z2347,Z2347⟩,⟨Z3417,Z7107,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z635 78),Z4692,(R Z7687 u64 64),(R u78 Z635 78)⟩,⟨(R Z1736 u42 42),(R Z5480 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2672,(R Z6654 u40 40),Z2672,Z2672⟩,⟨Z3639,(R Z7224 u47 47),Z3639,Z3639⟩⟩,⟨⟨Z926,(R (R Z4998 u79 79) u120 120),(R (R Z7820 u40 40) u47 47),Z926⟩,⟨(R u117 Z1914 117),Z5794,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2846 117),Z6827,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3830,Z7341,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3837,Z7351,(R u1 Z10 1)⟩,⟨Z940,(R (R Z5008 u79 79) u120 120),(R (R Z7829 u64 64) u110 110),Z940⟩,⟨Z1933,(R Z5813 u120 120),Z1933,Z1933⟩,⟨(R Z2881 u64 64),(R Z6833 u40 40),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4154 u86 86),(R (R Z7455 u31 31) u40 40),(R u68 Z173 68)⟩,⟨Z1163,(R Z5132 u86 86),Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R Z6146 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3158,(R Z6989 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z421 65),(R Z4362 u91 91),Z7576,(R u65 Z421 65)⟩,⟨(R Z1367 u31 31),(R Z5308 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2438,(R Z6426 u40 40),Z2438,Z2438⟩,⟨Z3425,Z7113,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z680 78),(R Z4714 u120 120),(R (R Z7696 u30 30) u64 64),(R u78 Z680 78)⟩,⟨Z1744,(R Z5494 u91 91),Z1744,Z1744⟩,⟨(R u124 Z2700 124),(R Z6678 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3647,Z7230,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z7398,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R Z5052 u79 79) u120 120),(R Z7848 u64 64),(R u4 Z984 4)⟩,⟨(R Z1974 u110 110),Z5958,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2937 121),(R Z6872 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z225,(R Z4188 u86 86),(R (R Z7475 u40 40) u110 110),Z225⟩,⟨(R u32 Z1197 32),(R (R Z5168 u86 86) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2212 u47 47),(R Z6221 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7023 u40 40) u110 110),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4420,Z7635,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1474,Z5339,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6491 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R Z7143 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z707,(R (R (R Z4917 u79 79) u86 86) u120 120),(R Z7728 u110 110),Z707⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,⟨(R u53 Z2736 53),Z6733,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3727,(R (R Z7248 u30 30) u31 31),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4074 u79 79),Z7416,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5074 u86 86),Z1023,Z1023⟩,⟨Z2013,(R Z6026 u64 64),Z2013,Z2013⟩,⟨(R u57 Z3013 57),Z6910,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z310,Z4246,(R Z7503 u31 31),Z310⟩,⟨(R u121 Z1268 121),Z5200,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,Z6302,Z2237,Z2237⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),Z4548,(R Z7653 u31 31),(R u4 Z555 4)⟩,⟨Z1533,(R Z5404 u120 120),Z1533,Z1533⟩,⟨Z2602,(R Z6542 u30 30),Z2602,Z2602⟩,⟨Z3566,(R Z7170 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z4946 u79 79),(R (R (R Z7756 u30 30) u40 40) u47 47),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z5576,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),Z6779,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3763,(R Z7278 u40 40),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4116 u79 79),Z7436,(R u4 Z157 4)⟩,⟨(R Z1100 u30 30),(R (R Z5097 u86 86) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6094,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u124 Z3096 124),(R Z6956 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4308,(R (R Z7530 u30 30) u64 64),(R u68 Z365 68)⟩,⟨Z1317,Z5230,Z1317,Z1317⟩,⟨(R Z2318 u47 47),Z6354,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3373,(R Z7081 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z592 68),(R Z4634 u120 120),(R (R Z7675 u40 40) u47 47),(R u68 Z592 68)⟩,⟨Z1659,(R Z5448 u91 91),Z1659,Z1659⟩,⟨Z2649,(R (R Z6592 u31 31) u47 47),Z2649,Z2649⟩,⟨Z3613,(R Z7198 u110 110),Z3613,Z3613⟩⟩,⟨⟨Z890,(R Z4970 u79 79),(R (R Z7790 u31 31) u64 64),Z890⟩,⟨(R u53 Z1885 53),(R Z5703 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z6803 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3797,(R Z7314 u40 40),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R (R Z7364 u31 31) u40 40),(R u1 Z14 1)⟩,⟨Z956,(R (R Z5025 u79 79) u120 120),(R (R Z7834 u40 40) u47 47),Z956⟩,⟨(R Z1947 u40 40),(R Z5828 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2914 57),(R (R Z6842 u30 30) u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4159 u86 86),(R Z7459 u31 31),(R u1 Z180 1)⟩,⟨Z1169,(R Z5137 u86 86),Z1169,Z1169⟩,⟨(R u106 Z2177 106),(R Z6168 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z6995 u30 30) u40 40),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4380,(R (R Z7596 u30 30) u64 64),(R u65 Z428 65)⟩,⟨(R u32 Z1406 32),(R Z5316 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2448 u112 112),Z6450,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3443,(R Z7117 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z686 78),Z4730,(R (R Z7704 u31 31) u64 64),(R u78 Z686 78)⟩,⟨(R u106 Z1752 106),(R (R Z5499 u91 91) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2715 u120 120),(R (R Z6692 u47 47) u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3675,(R Z7234 u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3898 u79 79),(R Z7402 u31 31),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R (R Z5058 u86 86) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1990,Z5974,Z1990,Z1990⟩,⟨(R u121 Z2941 121),(R Z6881 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z251,(R Z4196 u91 91),(R Z7480 u47 47),Z251⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5179 u86 86) u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2220,(R Z6230 u64 64),Z2220,Z2220⟩,⟨Z3245,(R Z7030 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z512,Z4484,Z7641,Z512⟩,⟨Z1479,(R Z5359 u120 120),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6498 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3506,Z7156,Z3506,Z3506⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4922 u79 79) u91 91),(R Z7732 u64 64),(R (R Z729 u31 31) u47 47)⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨(R u117 Z2740 117),Z6743,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7255 u30 30),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4088 u79 79),Z7423,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5080 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2021,Z6042,Z2021,Z2021⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6931 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4256 u91 91),(R Z7508 u110 110),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,(R Z6314 u31 31),Z2241,Z2241⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z563 4),Z4602,(R Z7658 u31 31),(R u4 Z563 4)⟩,⟨Z1594,(R Z5413 u120 120),Z1594,Z1594⟩,⟨(R Z2610 u122 122),(R (R Z6553 u30 30) u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3575,Z7186,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4952 u79 79) u91 91),(R (R Z7762 u30 30) u64 64),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5582 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z6784 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3778,(R Z7284 u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4124 u86 86),(R Z7441 u47 47),(R u68 Z161 68)⟩,⟨Z1135,(R Z5103 u86 86),Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R Z6100 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z6972 u30 30),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4312,(R Z7546 u40 40),(R u68 Z372 68)⟩,⟨Z1326,Z5249,Z1326,Z1326⟩,⟨Z2332,(R Z6366 u31 31),Z2332,Z2332⟩,⟨Z3382,(R Z7089 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z619,Z4648,Z7680,Z619⟩,⟨(R u65 Z1698 65),(R Z5456 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6626 u64 64),Z2661,Z2661⟩,⟨Z3617,Z7204,Z3617,Z3617⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4975 u79 79) u120 120),(R (R Z7796 u31 31) u64 64),(R Z911 u86 86)⟩,⟨(R u117 Z1900 117),(R Z5739 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),(R Z6820 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,(R Z7331 u64 64),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R Z7369 u31 31) u64 64),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R Z5034 u79 79),(R (R Z7838 u40 40) u110 110),(R Z968 u91 91)⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R Z6854 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4167 u86 86),(R Z7465 u47 47),(R u65 Z206 65)⟩,⟨Z1178,(R Z5146 u86 86),Z1178,Z1178⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6182,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7002 u31 31),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z440,Z4400,(R (R Z7619 u40 40) u110 110),Z440⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5323 u91 91) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6470 u40 40),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3462,(R Z7125 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4906 u79 79) u86 86) u91 91),(R Z7712 u40 40),(R u78 Z695 78)⟩,⟨Z1770,Z5523,Z1770,Z1770⟩,⟨(R u53 Z2724 53),(R Z6710 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R Z7238 u30 30),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4056 u79 79),Z7406,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5064 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,(R Z5989 u30 30),Z2004,Z2004⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6898 u47 47),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z269 78),Z4208,(R (R Z7485 u64 64) u110 110),(R u78 Z269 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5185 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2226,(R Z6270 u40 40),Z2226,Z2226⟩,⟨Z3256,(R (R Z7035 u47 47) u64 64),Z3256,Z3256⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4500 u120 120),(R Z7645 u30 30),(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,Z5372,Z1487,Z1487⟩,⟨Z2575,(R Z6518 u110 110),Z2575,Z2575⟩,⟨Z3531,(R (R Z7160 u40 40) u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u48 Z765 48),(R (R Z4933 u79 79) u120 120),(R (R (R Z7737 u30 30) u31 31) u110 110),(R u48 Z765 48)⟩,⟨Z1815,Z5560,Z1815,Z1815⟩,⟨(R u117 Z2745 117),Z6752,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,(R (R Z7262 u31 31) u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4100 u79 79),(R Z7428 u40 40),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R Z5086 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,Z6058,Z2026,Z2026⟩,⟨(R u121 Z3039 121),(R Z6937 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z334,Z4268,(R Z7512 u30 30),Z334⟩,⟨Z1302,(R Z5216 u91 91),Z1302,Z1302⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6326 u40 40),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3341,(R Z7072 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z577 68),Z4614,Z7665,(R u68 Z577 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5423 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2632,(R (R Z6565 u30 30) u64 64),Z2632,Z2632⟩,⟨Z3582,Z7190,Z3582,Z3582⟩⟩,⟨⟨Z873,(R (R Z4958 u79 79) u91 91),(R (R Z7768 u30 30) u64 64),Z873⟩,⟨(R u68 Z1860 68),Z5679,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),Z6788,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3784,(R Z7290 u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4130 u86 86) u91 91),(R Z7445 u30 30),(R u68 Z165 68)⟩,⟨Z1152,(R Z5109 u86 86),Z1152,Z1152⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6114,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6977,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4328 u91 91),(R Z7555 u40 40),(R u68 Z379 68)⟩,⟨(R Z1337 u122 122),Z5257,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2344 u110 110),Z6394,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,Z7093,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z632 78),Z4686,(R (R Z7684 u64 64) u110 110),(R u78 Z632 78)⟩,⟨Z1715,(R Z5475 u91 91),Z1715,Z1715⟩,⟨Z2666,(R Z6642 u47 47),Z2666,Z2666⟩,⟨Z3633,(R Z7214 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z916 u86 86),(R Z4993 u79 79),(R (R Z7816 u47 47) u64 64),(R Z916 u86 86)⟩,⟨(R u117 Z1909 117),(R Z5749 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),Z6824,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3827,(R Z7337 u40 40),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7387 u40 40) u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z5046 u79 79),(R (R Z7842 u40 40) u64 64),(R u4 Z976 4)⟩,⟨Z1966,(R Z5865 u120 120),Z1966,Z1966⟩,⟨(R u57 Z2927 57),(R Z6868 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4176 u86 86) u120 120),Z7469,(R u65 Z213 65)⟩,⟨Z1182,(R Z5163 u86 86),Z1182,Z1182⟩,⟨Z2204,(R Z6198 u31 31),Z2204,Z2204⟩,⟨Z3211,(R (R Z7008 u31 31) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4408 u120 120),(R (R Z7629 u64 64) u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5329,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R Z6482 u47 47),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3489,(R Z7135 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4912 u79 79) u86 86),(R (R Z7720 u40 40) u47 47),(R (R u78 Z702 78) u110 110)⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R Z6722 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3721,(R Z7244 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4064 u79 79) u91 91),Z7412,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5069 u86 86) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2009,Z6010,Z2009,Z2009⟩,⟨Z2999,Z6905,Z2999,Z2999⟩⟩,⟨⟨Z302,Z4232,Z7490,Z302⟩,⟨(R u57 Z1242 57),(R Z5192 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R Z6290 u64 64),Z2233,Z2233⟩,⟨Z3260,Z7042,Z3260,Z3260⟩⟩,⟨⟨Z546,Z4520,(R (R Z7649 u30 30) u47 47),Z546⟩,⟨Z1497,(R Z5393 u120 120),Z1497,Z1497⟩,⟨Z2583,(R (R Z6533 u30 30) u31 31),Z2583,Z2583⟩,⟨Z3540,Z7165,Z3540,Z3540⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4940 u79 79),(R (R Z7747 u30 30) u64 64),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1822 4),Z5565,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z6761 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3759,(R Z7269 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4108 u79 79) u120 120),Z7432,(R u4 Z153 4)⟩,⟨Z1082,(R (R Z5091 u86 86) u91 91),Z1082,Z1082⟩,⟨Z2060,(R Z6078 u40 40),Z2060,Z2060⟩,⟨(R u124 Z3086 124),(R Z6943 u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4297 u120 120),Z7520,(R u4 Z345 4)⟩,⟨(R Z1313 u30 30),Z5224,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6342,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3355,(R Z7076 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z586 68),Z4626,Z7671,(R u68 Z586 68)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5429 u91 91),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2639,(R Z6574 u31 31),Z2639,Z2639⟩,⟨Z3593,Z7194,Z3593,Z3593⟩⟩,⟨⟨Z885,(R (R Z4964 u79 79) u91 91),(R (R (R Z7783 u31 31) u40 40) u110 110),Z885⟩,⟨Z1871,(R Z5694 u120 120),Z1871,Z1871⟩,⟨(R (R Z2805 u86 86) u120 120),Z6794,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3791,(R Z7298 u31 31),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4136 u86 86),(R Z7451 u30 30),(R u68 Z169 68)⟩,⟨Z1157,(R Z5114 u86 86),Z1157,Z1157⟩,⟨(R u121 Z2121 121),(R Z6129 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4346 u91 91),Z7567,(R u1 Z392 1)⟩,⟨Z1349,Z5290,Z1349,Z1349⟩,⟨(R u48 Z2350 48),(R Z6409 u30 30),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,(R Z7108 u30 30),Z3418,Z3418⟩⟩,⟨⟨Z644,(R Z4694 u120 120),(R (R Z7688 u30 30) u31 31),Z644⟩,⟨(R Z1737 u42 42),(R Z5482 u91 91),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2678,(R (R Z6658 u40 40) u110 110),Z2678,Z2678⟩,⟨Z3641,(R Z7226 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z928,(R Z5000 u79 79),(R Z7821 u40 40),Z928⟩,⟨(R u117 Z1917 117),Z5795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),(R Z6828 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3831,(R Z7342 u64 64),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37956 ok37956)
