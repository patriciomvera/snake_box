import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35220 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 918828890909671468) (lf 855775192826740774) (lf 548869)) (node (lf 12416524455) (lf 112155823800366) (lf 12416524455) (lf 12416524455)) (node (lf 14027382927) (lf 1026938370838528086) (lf 14027382927) (lf 14027382927)) (node (lf 909415) (lf 7231817309306648477710) (lf 909415) (lf 909415))) (node (node (lf 5167751181) (lf 139646432886791) (lf 5167751181) (lf 5167751181)) (node (lf 12550840499) (lf 981883680853753908) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1022405086275698708) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089211) (lf 990879888884105236) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 123154228772960) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 1135026961187029046) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 15571116092) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 7010555464011580047382) (lf 3506477) (lf 3506477))) (node (node (lf 4228046863) (lf 9298077842039919706156) (lf 4228046863) (lf 4228046863)) (node (lf 12027664485213765386246) (lf 112158239785036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13208400242012121219142) (lf 7969714092754625363980) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277151) (lf 6789149504627947126816) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 112159112134702) (lf 990906279042613296) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 139646433132590) (lf 12550758563) (lf 12550758563)) (node (lf 5436448841) (lf 9371972930014716657754) (lf 5436448841) (lf 5436448841)) (node (lf 974931) (lf 8191075022739054264334) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 1144026463994478597) (lf 3288473615) (lf 3288473615)) (node (lf 11363446580124630417428) (lf 8486511179185817124916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 7969822183543728963604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563942553) (lf 138546787581959) (lf 14563942553) (lf 14563942553)) (node (lf 11658900734477227950124) (lf 1144052852273938486) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 140202833862871) (lf 15571116252) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424567) (lf 990899680227917846) (lf 3424567) (lf 3424567))) (node (node (lf 3422855203) (lf 9371909854331165917228) (lf 3422855203) (lf 3422855203)) (node (lf 15638012103) (lf 1008918474770874444) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542568) (lf 990888684440387596) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424615) (lf 990893083829141536) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 139647037456430) (lf 120960775290940) (lf 1368199)) (node (lf 130304007577741) (lf 123153356161070) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 9372081019704308629600) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 990896381156114446) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 138547525812308) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 1008908577555300406) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374549144) (lf 124805307662368) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227907) (lf 999920073488187412) (lf 3227907) (lf 3227907))) (node (node (lf 981886983751221386) (lf 6862999537914772619308) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819243169) (lf 8043744288718243676218) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212121) (lf 7010429357724455305228) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 7969714100451206758426) (lf 3162439) (lf 3162439))) (node (node (lf 99517413499043) (lf 9371981911925203976236) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 1144031961552699476) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 8191291194421656813580) (lf 1941731) (lf 1941731)) (node (lf 3424627) (lf 990899680899006496) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384601) (lf 112159112134710) (lf 990910678565584966) (lf 1384601)) (node (lf 3288719405) (lf 1008905279020384308) (lf 3288719405) (lf 3288719405)) (node (lf 1531270608053633044) (lf 1022413881831981068) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 5903651739295679725588) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704687637) (lf 1135024762902249558) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 123151745450038) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 96763667513392) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 6493974572352735019030) (lf 3375389) (lf 3375389))) (node (node (lf 2214813719) (lf 94566053494828) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 5903651734897633214476) (lf 843875) (lf 843875)) (node (lf 3473749) (lf 999883785980313626) (lf 3473749) (lf 3473749))) (node (node (lf 56628540203047) (lf 117653515976750) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 126451891093588) (lf 121509793849485) (lf 121509793849485)) (node (lf 893005) (lf 6493929531958414721038) (lf 893005) (lf 893005)) (node (lf 3473789) (lf 1044931881579446308) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 1008900880973791239) (lf 8191210143922015158310) (lf 1335429)) (node (lf 15637749925) (lf 1026932871938015278) (lf 15637749925) (lf 15637749925)) (node (lf 14966939847) (lf 9298194958719975735382) (lf 14966939847) (lf 14966939847)) (node (lf 7449927727) (lf 990876589946519566) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 1008908577555300359) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 98964100251700) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 81370504724500) (lf 122609976631447) (lf 122609976631447)) (node (lf 208915598884972) (lf 7010501419716539875348) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5972893717) (lf 1144037459580928096) (lf 5972893717) (lf 5972893717)) (node (lf 1126002723126591642) (lf 123153356161078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701911) (lf 127558584090686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440943) (lf 7969822184643240591382) (lf 3440943) (lf 3440943))) (node (node (lf 10551816850932691550222) (lf 1008900880974118956) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023044291) (lf 8265105227498765598796) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 738667308729532428) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 990883188224344096) (lf 3440993) (lf 3440993)))) (node (node (node (lf 565253) (lf 117656670355502) (lf 120958627577912) (lf 565253)) (node (lf 26941055131685) (lf 1035945568885194798) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223377) (lf 1135026961187274842) (lf 6510223377) (lf 6510223377)) (node (lf 679987) (lf 7010555459613533536270) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 117653516222471) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 1026919679140855860) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 127558583762966) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783935) (lf 936830091722719252) (lf 17114783935) (lf 17114783935))) (node (node (lf 221195) (lf 1144052852743716988) (lf 221195) (lf 221195)) (node (lf 69823216705591) (lf 8486421110491804434490) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 6493893502061884063756) (lf 17114587355) (lf 17114587355)) (node (lf 3309881) (lf 8191327228716233981974) (lf 3309881) (lf 3309881))) (node (node (lf 12013838499) (lf 9298140892434703007788) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 9371972922318135263308) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 7010591487311040937996) (lf 909421) (lf 909421)) (node (lf 3441003) (lf 882793492458733600) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605869320014184452) (lf 981883683739484212) (lf 15571058748) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 125352379449390) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1144039658134372452) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 990899679691046926) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 981902375437156438) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1135009369000722486) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 124809335013408) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 6125012669280108625942) (lf 3514795) (lf 3514795))) (node (node (lf 4093911067) (lf 8264952087519248678956) (lf 4093911067) (lf 4093911067)) (node (lf 1515681) (lf 963872582892437562) (lf 1515681) (lf 1515681)) (node (lf 15101321425) (lf 8191020978444014092300) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 7010510430214329516058) (lf 3342663) (lf 3342663))) (node (node (lf 125905692598437) (lf 98959670804526) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504387) (lf 119854821228628) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 127558113918988) (lf 1958115) (lf 1958115)) (node (lf 3375481) (lf 1044949473497317408) (lf 3375481) (lf 3375481)))) (node (node (node (lf 5033385995) (lf 119855693643830) (lf 999920077514719312) (lf 5033385995)) (node (lf 11879686313) (lf 8043618184630142189620) (lf 11879686313) (lf 11879686313)) (node (lf 52232775721031) (lf 1022431474018287628) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654554501334) (lf 7674539170375017906196) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 98966046916740) (lf 1144031962157006934) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 138546787287094) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 101161714024504) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359007) (lf 7231844335302459260950) (lf 3359007) (lf 3359007))) (node (node (lf 2214780943) (lf 7896044227642150830124) (lf 2214780943) (lf 2214780943)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 7010456379322219577356) (lf 1859747) (lf 1859747)) (node (lf 3408215) (lf 990896381961420826) (lf 3408215) (lf 3408215))) (node (node (lf 1035920284480454790) (lf 126450682740782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 139646433427540) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 7231799294908138962958) (lf 7315693613) (lf 7315693613)) (node (lf 3383707) (lf 972867685371576356) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 1135001673023848492) (lf 1044936280431329328) (lf 1335431)) (node (lf 3154485291) (lf 1144026463994478638) (lf 3154485291) (lf 3154485291)) (node (lf 16040845455) (lf 9372081014206750490710) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 6789122473134578204686) (lf 2089199) (lf 2089199))) (node (node (lf 918828891648401540) (lf 1144016568389681157) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579237) (lf 963869284357554228) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 1022431474555158548) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549853) (lf 6494001592850987663380) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268893333) (lf 1144039658604183652) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 125352379449398) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087639) (lf 1022439174492110918) (lf 6376087639) (lf 6376087639)) (node (lf 3309873) (lf 999881586957058070) (lf 3309873) (lf 3309873))) (node (node (lf 10551960982613441822734) (lf 1135001672419541036) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5436416071) (lf 9298122895628379537484) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 8191093036038052151308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 7010555469509138186272) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1613957) (lf 125353251864622) (lf 8191327247407931654200) (lf 1613957)) (node (lf 33538124849165) (lf 1008926169741606958) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206729) (lf 1026943868396666976) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 7010591488410552565774) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 119852807913479) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 9371981916323250487348) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769417) (lf 1022431474957811738) (lf 66526963769417) (lf 66526963769417)) (node (lf 9408965512754617893054) (lf 127553281425428) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6107389979) (lf 94561624244268) (lf 6107389979) (lf 6107389979)) (node (lf 4228309039) (lf 963872580610719802) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 8190993956846249820172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473723) (lf 6125039693076896153626) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 1008900882584829996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996995) (lf 1135019264605880396) (lf 5167996995) (lf 5167996995)) (node (lf 909411) (lf 120955674787852) (lf 909411) (lf 909411)) (node (lf 3408241) (lf 999887084515196960) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646727) (lf 98964099989509) (lf 990910678028714046) (lf 1646727)) (node (lf 34637904994343) (lf 1135033558256893998) (lf 34637904994343) (lf 34637904994343)) (node (lf 981902380672499858) (lf 9372081023002843512934) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523817079) (lf 127558113935374) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1008923970718318599) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 981896874993221686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388194831515674) (lf 124805576097828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227913) (lf 7231817313704694988822) (lf 3227913) (lf 3227913))) (node (node (lf 2214764557) (lf 9371756731943835041836) (lf 2214764557) (lf 2214764557)) (node (lf 5570601027) (lf 8412697184591615311930) (lf 5570601027) (lf 5570601027)) (node (lf 15101305041) (lf 6124994649384040972300) (lf 15101305041) (lf 15101305041)) (node (lf 3457357) (lf 990888685379911706) (lf 3457357) (lf 3457357))) (node (node (lf 8412490009117514285188) (lf 981883680853491758) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921869) (lf 1035951066443415636) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 6493920524759159963662) (lf 1859787) (lf 1859787)) (node (lf 3473785) (lf 999920074293493792) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13624254603) (lf 123154362794038) (lf 1044957173836922968) (lf 13624254603)) (node (lf 3691421747) (lf 9371783757939645825076) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 124809334849548) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264353848) (lf 6051252713483388846100) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 84023517546404981246148614) (lf 1135026961791287386) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 1026938369496236086) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766861) (lf 972878682836893752) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178789) (lf 990879889018322966) (lf 3178789) (lf 3178789))) (node (node (lf 6375612431) (lf 837764096744439852) (lf 6375612431) (lf 6375612431)) (node (lf 125907840311491) (lf 1135009369001230394) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568224772871192612) (lf 8191048000041778364428) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277145) (lf 990910675612794906) (lf 3277145) (lf 3277145))) (node (node (lf 2751782949) (lf 918836583665713198) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 981902374564741206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 990874390923231246) (lf 16980484325) (lf 16980484325)) (node (lf 3506559) (lf 990906278237306916) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597579) (lf 8925921326) (lf 999895880608219184) (lf 1597579)) (node (lf 3959775243) (lf 125351037141038) (lf 3959775243) (lf 3959775243)) (node (lf 1071978771065159822) (lf 9298167939321234718810) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 202317522370608) (lf 7305631307199385174030) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 79174434898054) (lf 963882479503720524) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 981883682867068980) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 124809334915092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975096895) (lf 7010555462912068419604) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805780629) (lf 1144040757645852679) (lf 10805780629) (lf 10805780629)) (node (lf 4094074925) (lf 1135033558256894006) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 120960775381080) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473717) (lf 990896381692985366) (lf 3473717) (lf 3473717))) (node (node (lf 6509830161) (lf 8412679162496524402732) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 9298140910026889052236) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 792710504258076684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 8191147090228696973344) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 138547525812270) (lf 120959432949820) (lf 319495)) (node (lf 90673421238057828838834188) (lf 1135026961187029038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 9298194964217533874272) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 999877188910546958) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 125351037140997) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930803) (lf 918836583665713206) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509769) (lf 127558583795738) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072801) (lf 8191291198819703324692) (lf 2072801) (lf 2072801))) (node (node (lf 102264984453258) (lf 1008900880973807660) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 1035930175722389562) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 6124985642184786214924) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 1026915281094344748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 1008923970718318676) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 8191210129628363997196) (lf 811051) (lf 811051)) (node (lf 3506545) (lf 8191210140623480274976) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1646725) (lf 1135006071070359604) (lf 1044957172092092478) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 1144052852273938478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 1022401787203895308) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 675621311992741908) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 117656804851798) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 1135019264605519926) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610379350171) (lf 124805710315558) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 990876590483390486) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888104259596) (lf 981879282806997036) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 14161584323) (lf 9371927876426256826426) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 7969669056758351577100) (lf 15101206689) (lf 15101206689)) (node (lf 3342673) (lf 855768595756974106) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 1144013269854748718) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 1035953265466703956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023323630321834) (lf 8191020979543525720078) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375485) (lf 6789194542823244169252) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11476885643) (lf 8926462006) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 8486421107193269551156) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 124804099702798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1040507) (lf 720657308266528788) (lf 1040507) (lf 1040507))) (node (node (lf 117657945956486) (lf 1144034160575987719) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550600218) (lf 1008926169741606966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295962) (lf 118753900298300) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162407) (lf 7305658333195195957270) (lf 3162407) (lf 3162407))) (node (node (lf 6375563287) (lf 7896125292435443646508) (lf 6375563287) (lf 6375563287)) (node (lf 1026930679425286276) (lf 981896874993287244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 6789122472035066576908) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473755) (lf 1044957169676173338) (lf 3473755) (lf 3473755))) (node (node (lf 3825541157) (lf 1008908577555300398) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 8486511197877514797142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 6125012664882062114830) (lf 16980484269) (lf 16980484269)) (node (lf 94561624227845) (lf 8191147093527231856678) (lf 94561624227845) (lf 94561624227845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94566926155820) (lf 120957419618342) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 963882476215304238) (lf 15637749927) (lf 15637749927)) (node (lf 16040845521) (lf 9298185951520720978006) (lf 16040845521) (lf 16040845521)) (node (lf 1040495) (lf 7305604285601620901902) (lf 1040495) (lf 1040495))) (node (node (lf 81000834017446539126980612) (lf 139647037456438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1008905279020630068) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022407285298987028) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056411) (lf 8191075026037589147668) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 123153356161031) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078634) (lf 1144034160575987766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 972881979761164350) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 990888685111476246) (lf 3522861) (lf 3522861))) (node (node (lf 6375530511) (lf 9371864818334892130348) (lf 6375530511) (lf 6375530511)) (node (lf 14430052551) (lf 1135019264605585484) (lf 14430052551) (lf 14430052551)) (node (lf 13208400242012121219110) (lf 990879888347234316) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 747685503100567584) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 112159246352430) (lf 990910677089189936) (lf 106501)) (node (lf 12550758539) (lf 981902372551442478) (lf 12550758539) (lf 12550758539)) (node (lf 6510223437) (lf 1035947769116541018) (lf 6510223437) (lf 6510223437)) (node (lf 974899) (lf 1044923084009897998) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 11363464594523139899412) (lf 1008905280631341108) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332287348821) (lf 972859989528608790) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884494345342271550) (lf 990893083023835156) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14564139161) (lf 139646903238776) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 918836584202731578) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 127558584352862) (lf 17114603743) (lf 17114603743)) (node (lf 3473719) (lf 990900779739562006) (lf 3473719) (lf 3473719))) (node (node (lf 2886000675) (lf 8265123224305089069100) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 9298167931624653324364) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 8191147079233580695564) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457383) (lf 8191183119025716002848) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 98964972421172) (lf 999917870841004092) (lf 1630343)) (node (lf 130303739076749) (lf 1135030259721961518) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 9298194966416557129828) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 8191210130727875624974) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 139646433132549) (lf 14027202705) (lf 14027202705)) (node (lf 65425170178103) (lf 1026922976333217846) (lf 65425170178103) (lf 65425170178103)) (node (lf 1008925627905540248) (lf 1022425977802244128) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 127558113984532) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 810742496564248620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564849) (lf 8265105217603160948794) (lf 1564849) (lf 1564849)) (node (lf 15101321437) (lf 7231790286609372577804) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 990879889286758426) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565667) (lf 1135001672419835948) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 1008926169741606996) (lf 1663171) (lf 1663171)) (node (lf 2056429) (lf 990910674673270796) (lf 2056429) (lf 2056429)) (node (lf 3473779) (lf 7674737335355692335136) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1646745) (lf 5637586949) (lf 990910679236673616) (lf 1646745)) (node (lf 3288719401) (lf 1026919677798301748) (lf 3288719401) (lf 3288719401)) (node (lf 1531272257522401300) (lf 1022418279878557708) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783975) (lf 6789095454835348815892) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980840614172431630340) (lf 1144031961552699397) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 125351037141046) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 1022431476434206768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 6789122477532624715798) (lf 3391773) (lf 3391773))) (node (node (lf 2214813711) (lf 1135001672419295276) (lf 2214813711) (lf 2214813711)) (node (lf 46734412128323) (lf 9371954898024021098554) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876195) (lf 6493947545257412608012) (lf 1876195) (lf 1876195)) (node (lf 3490133) (lf 127553684078618) (lf 3490133) (lf 3490133))) (node (node (lf 88858040197222780681601030) (lf 119852807667758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 1135033558256894036) (lf 121510062301381) (lf 121510062301381)) (node (lf 892973) (lf 6789077437138304417806) (lf 892973) (lf 892973)) (node (lf 3506557) (lf 7010591500505180471332) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 1008900883591462956) (lf 990910676418101286) (lf 1597573)) (node (lf 15637815465) (lf 1035940071326973998) (lf 15637815465) (lf 15637815465)) (node (lf 14966939791) (lf 9371981935014948159574) (lf 14966939791) (lf 14966939791)) (node (lf 8523735087) (lf 8191048001141289992206) (lf 8523735087) (lf 8523735087))) (node (node (lf 774698310208405636) (lf 1026922978548154426) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 837768498751226002) (lf 1144013269855010868) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 118211661586583) (lf 124804502355988) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065690684) (lf 7231862348601457147924) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825475609) (lf 1144037459715145824) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 1135030259721961526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338135) (lf 972885278296047684) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 8191183113528157863958) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613844508694) (lf 1026915279752036396) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15503909063) (lf 8412679180088710447180) (lf 15503909063) (lf 15503909063)) (node (lf 131407277777063) (lf 7010501415318493364236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473761) (lf 8191102054232423186464) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155205) (lf 117656804573230) (lf 127555697344568) (lf 1155205)) (node (lf 33538393350181) (lf 117655797940270) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632368042000) (lf 1144034160576233562) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13651140118577370775602) (lf 7674638246268285353998) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3288604689) (lf 117656804573268) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 9371972909123995729972) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 1022405086678351898) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114718431) (lf 972858889278554132) (lf 17114718431) (lf 17114718431))) (node (node (lf 483355) (lf 1144052852273938439) (lf 483355) (lf 483355)) (node (lf 4228341807) (lf 918836586618650682) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 639588116927201292) (lf 17114587351) (lf 17114587351)) (node (lf 3359035) (lf 999920073622405142) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 9371927868729675431980) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1035940072535146572) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 855760899175579660) (lf 893027) (lf 893027)) (node (lf 3457387) (lf 936836688792485920) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187975) (lf 1008905281503756340) (lf 127558247759932) (lf 1187975)) (node (lf 1062944631225090188) (lf 1135032458745249838) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 9372081021903331885156) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 990906276760911886) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 981902375571374166) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1144016568389681206) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 127558583844896) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3383707) (lf 6493947550754970746902) (lf 3383707) (lf 3383707))) (node (node (lf 1812111373) (lf 8412526040109193527340) (lf 1812111373) (lf 1812111373)) (node (lf 1450145) (lf 9298122885732774887482) (lf 1450145) (lf 1450145)) (node (lf 15101321377) (lf 1044916486805815308) (lf 15101321377) (lf 15101321377)) (node (lf 3375437) (lf 6789194537325686030362) (lf 3375437) (lf 3375437))) (node (node (lf 125906229469349) (lf 837768490630152238) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698504331) (lf 1135026961187029076) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 5682263785514463297550) (lf 2056431) (lf 2056431)) (node (lf 3408249) (lf 990910676015448096) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9597722763) (lf 123151745204229) (lf 127558114476112) (lf 9597722763)) (node (lf 11879686289) (lf 8264979113515059462196) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 972854491970469900) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440164409) (lf 990876590349172756) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 98966248267908) (lf 1008926172358901850) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 139646433132598) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 124806918275128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440927) (lf 7305631311597431685142) (lf 3440927) (lf 3440927))) (node (node (lf 4228128791) (lf 8043618180232095678508) (lf 4228128791) (lf 4228128791)) (node (lf 97926090784102505085681668) (lf 1035930176930496570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 8191210137324945391642) (lf 3424599) (lf 3424599))) (node (node (lf 126455112851590) (lf 8053506094) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306155323533) (lf 1144052852273938516) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 7305586271203111387150) (lf 8389501005) (lf 8389501005)) (node (lf 3408255) (lf 120957285400612) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 1144008872278605868) (lf 855780690384879664) (lf 1597575)) (node (lf 3959791659) (lf 117653516222510) (lf 3959791659) (lf 3959791659)) (node (lf 1071978771065159878) (lf 8412724223781565628506) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7449747505) (lf 720654009731645454) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171471) (lf 1144016568860000314) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 9298122882434240004148) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 972858890016981012) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980484317) (lf 747678906030800916) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805780631) (lf 1144039658738401380) (lf 10805780631) (lf 10805780631)) (node (lf 4094124077) (lf 1135032458745249846) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 127558584156230) (lf 8523604059) (lf 8523604059)) (node (lf 3375413) (lf 127553415643158) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1144008871808499756) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 9371909871923351961676) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 747674507984289804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 7674638256163890004000) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 8926461998) (lf 120959030247484) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1026940568519524398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206673) (lf 9298185957018279116896) (lf 15101206673) (lf 15101206673)) (node (lf 2007219) (lf 8191183109130111352846) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 119855827861588) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 1135006070466347060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769369) (lf 972862188551864346) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114833121) (lf 990896381558767636) (lf 17114833121) (lf 17114833121))) (node (node (lf 6107389979) (lf 837764092583591980) (lf 6107389979) (lf 6107389979)) (node (lf 69823216672815) (lf 981886979388637242) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 5682263784414951669772) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506491) (lf 6493974574551758274586) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 9298167914032467279916) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 1144026463994839116) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 999876089398919180) (lf 909387) (lf 909387)) (node (lf 3441009) (lf 127554086731808) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1187973) (lf 98964972961844) (lf 8191327250706466537534) (lf 1187973)) (node (lf 26941189316623) (lf 1144040757645852718) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369477) (lf 1144052852273938552) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 1044957168870866958) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 1008918473160097846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 127558583877668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 7305604289999667413014) (lf 3260681) (lf 3260681))) (node (node (lf 4093911061) (lf 837764092583657516) (lf 4093911061) (lf 4093911061)) (node (lf 5570617411) (lf 8486484160886587736122) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 6789077436038792790028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490125) (lf 828746997858500634) (lf 3490125) (lf 3490125))) (node (node (lf 8412526037914533249156) (lf 1008905279020367918) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 123153356161108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 666610814203101198) (lf 1859755) (lf 1859755)) (node (lf 3506553) (lf 127558114082848) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10403045515) (lf 125351036895237) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 918833285667848244) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 127558583681036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264353848) (lf 6125039689778361270292) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 118207768879251) (lf 1135026961925505114) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064487979) (lf 117655797940278) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218701) (lf 127558584041528) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 6375858209) (lf 9297996777246626889772) (lf 6375858209) (lf 6375858209)) (node (lf 125907840344261) (lf 1144016568390189114) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 1044919785340747788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359067) (lf 8191327230915257237530) (lf 3359067) (lf 3359067))) (node (node (lf 3288670247) (lf 102260219002926) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 9298140915524447191126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 8191029986742780477454) (lf 15906676941) (lf 15906676941)) (node (lf 3539327) (lf 8191291207615796346916) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335443) (lf 3624255495) (lf 127555160473648) (lf 1335443)) (node (lf 11611234467) (lf 126450682986542) (lf 11611234467) (lf 11611234467)) (node (lf 1071978771065127054) (lf 9371954915616207143002) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260282928) (lf 7674566188674247294990) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1187857) (lf 1008918475777507404) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 9298140896832749518900) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 127558583746580) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 990888684977258516) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 1144040758250029158) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 1144040757645852726) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321435) (lf 999917871176597592) (lf 15101321435) (lf 15101321435)) (node (lf 3522869) (lf 8191210135125922136086) (lf 3522869) (lf 3522869))) (node (node (lf 15100813457) (lf 8486466138791496826924) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 9371927886321861476428) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659657) (lf 7010555458514021908492) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539301) (lf 828750296393383968) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 139646432821253) (lf 972891874627551292) (lf 581639)) (node (lf 97318390292621) (lf 1144034160575987758) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 127552878772238) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 126450682986503) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 102260219002934) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 1022408385615937568) (lf 123709622509721) (lf 123709622509721)) (node (lf 17047716064) (lf 1044949472692011028) (lf 17047716064) (lf 17047716064))) (node (node (lf 119857170497674) (lf 94566053429292) (lf 119857170497674) (lf 119857170497674)) (node (lf 17047216314) (lf 102262635135034) (lf 17047216314) (lf 17047216314)) (node (lf 1585320401457315872) (lf 6493920523659648335884) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 9298185928430976794668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679563) (lf 1026938369496236116) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 990899679556829196) (lf 614443) (lf 614443)) (node (lf 3539313) (lf 7305793446681575456800) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1253521) (lf 1144013270325116980) (lf 1044949475913236548) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 837768490630168628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531272257522516036) (lf 1022405085738827788) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800663) (lf 7010438369321756573716) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1135024762163740677) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1144026463994478646) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 1022421580158320678) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303))) (node (node (lf 1279055281669750804) (lf 1008900880973873196) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 14161600707) (lf 8412724206189379584058) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 990874390789013516) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375445) (lf 936833390257602586) (lf 3375445) (lf 3375445))) (node (node (lf 56628003282983) (lf 102258474139694) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124496039062568972) (lf 125352379449428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 5682272792713718054926) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 792723698397610020) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624369291) (lf 9060679734) (lf 13624369291) (lf 13624369291)) (node (lf 3691405347) (lf 918833288083767348) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038389123694614) (lf 1022431474152505358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 7010483405318030360596) (lf 1007707) (lf 1007707))) (node (node (lf 117657878806662) (lf 1144034161180262490) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178115550791936065562) (lf 1026940568519524406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1135030266232520908) (lf 124809065988156) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3375405) (lf 8191102048734865047574) (lf 3375405) (lf 3375405))) (node (node (lf 4228079631) (lf 8265060173910305767468) (lf 4228079631) (lf 4228079631)) (node (lf 1026932878448541828) (lf 1008918473160163404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 720652910220017676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490139) (lf 6789140497428692369440) (lf 3490139) (lf 3490139))) (node (node (lf 3825606697) (lf 102262634922030) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 1008923972329013334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 6493947546356924235790) (lf 15906480301) (lf 15906480301)) (node (lf 94566925910060) (lf 1044931881713664038) (lf 94566925910060) (lf 94566925910060)))))) (node (node (node (node (node (lf 1138821) (lf 94563637493767) (lf 999890383050080294) (lf 1138821)) (node (lf 11879653541) (lf 981896874993221678) (lf 11879653541) (lf 11879653541)) (node (lf 14966988943) (lf 9371972927815693402198) (lf 14966988943) (lf 14966988943)) (node (lf 909359) (lf 7674539167076483022862) (lf 909359) (lf 909359))) (node (node (lf 112709673787531) (lf 102263507550266) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 1026919677798547508) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1022408384810631188) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 1044923084412551188) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 123154362990688) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078618) (lf 1026943867054456886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 120959030550590) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359023) (lf 8191147084731138834454) (lf 3359023) (lf 3359023))) (node (node (lf 6375858199) (lf 963864884029325356) (lf 6375858199) (lf 6375858199)) (node (lf 14430036163) (lf 1144026463994544204) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563297027211302) (lf 8191075021639542636556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375457) (lf 7010510433512864399392) (lf 3375457) (lf 3375457)))) (node (node (node (lf 172037) (lf 5637521413) (lf 8191327243009885143088) (lf 172037)) (node (lf 837764100167843978) (lf 1008923970718318638) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448785) (lf 9298194960918998990938) (lf 5436448785) (lf 5436448785)) (node (lf 811091) (lf 990883187016384526) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1144026463994478599) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 9298167918430513791028) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 1022435872735952918) (lf 66526426882133) (lf 66526426882133)) (node (lf 115457101795695841518534718) (lf 1044936278552281108) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7969822190145161576596) (lf 139647037456504) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576148527) (lf 7896125300132025040954) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070935) (lf 5903597691702104670220) (lf 14967070935) (lf 14967070935)) (node (lf 3227961) (lf 990906277297782806) (lf 3227961) (lf 3227961))) (node (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 9371954907919625748556) (lf 14564270277) (lf 14564270277)) (node (lf 128108541313192) (lf 1044931879968833548) (lf 128108541313192) (lf 128108541313192)) (node (lf 3359083) (lf 1044936279357587488) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598041) (lf 837768495663366196) (lf 127557845057596) (lf 598041)) (node (lf 792728653582860428) (lf 1144037459110920238) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 9371981942711529554020) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 7305793436785970806798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 139646433132551) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1035930175722176566) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866572952) (lf 972865487086747680) (lf 123159866572952) (lf 123159866572952)) (node (lf 3416479) (lf 1044957169273520148) (lf 3416479) (lf 3416479))) (node (node (lf 2214813717) (lf 7896017206044386557996) (lf 2214813717) (lf 2214813717)) (node (lf 1564833) (lf 8412679170193105797178) (lf 1564833) (lf 1564833)) (node (lf 123710025212065) (lf 7674512144379207122956) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227975) (lf 8191075029336124031002) (lf 3227975) (lf 3227975))) (node (node (lf 125906229436579) (lf 1144008871808794668) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794251) (lf 1026940568519524436) (lf 1794251) (lf 1794251)) (node (lf 1941707) (lf 8191327223218675843084) (lf 1941707) (lf 1941707)) (node (lf 3506547) (lf 990906277968871456) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646761) (lf 9060384822) (lf 8191327260602071187536) (lf 1646761)) (node (lf 3288719377) (lf 98964100005940) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 124803965485068) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 693635710502256660) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 1144031962022789206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 126450682986550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675162) (lf 124809335144496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 720658407778156566) (lf 3490077) (lf 3490077))) (node (node (lf 4228128795) (lf 1144008871808253996) (lf 4228128795) (lf 4228128795)) (node (lf 55530505183301) (lf 1026922977675739194) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 6789095450437302304780) (lf 1892579) (lf 1892579)) (node (lf 3539285) (lf 7674701303260138422298) (lf 3539285) (lf 3539285))) (node (node (lf 127004935774371) (lf 123151745204270) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 1144040757645852756) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 675618013457858574) (lf 8389501029) (lf 8389501029)) (node (lf 3539325) (lf 855774093315112996) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 1026915281966759980) (lf 8191327237512327004198) (lf 1138823)) (node (lf 15637881001) (lf 112158239719470) (lf 15637881001) (lf 15637881001)) (node (lf 16040845511) (lf 1135024762164019286) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 6125039686479826386958) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 102263507845178) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 8043744285419708792884) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1022424877485293588) (lf 135804653068487) (lf 135804653068487)) (node (lf 208915598884924) (lf 990882087907393556) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 5972959257) (lf 1035953267547095140) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 1144037459110920246) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523620447) (lf 127558584139844) (lf 8523620447) (lf 8523620447)) (node (lf 3244337) (lf 855766396733718550) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613844508686) (lf 1035922479140995116) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8486466154191170060422) (lf 8486466156383682871372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 7231862344203410636812) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490145) (lf 6789194540624220913696) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1220741) (lf 119855693643822) (lf 8191210153817619808312) (lf 1220741)) (node (lf 26941055082509) (lf 1135024762163740718) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 9372081016405773746266) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 990888684574605326) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 119852807913477) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 1035926878395613236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865737) (lf 124804905009178) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114718399) (lf 120956211658772) (lf 17114718399) (lf 17114718399))) (node (node (lf 745499) (lf 1144052852877934716) (lf 745499) (lf 745499)) (node (lf 69823216705583) (lf 9298077849736501100602) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479638) (lf 7010402336126691033100) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3391803) (lf 127558114000918) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 9298194953222417596492) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 936825693676208140) (lf 893003) (lf 893003)) (node (lf 3285391) (lf 972865486348320800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253511) (lf 1008905281637974068) (lf 8191237178713918963774) (lf 1253511)) (node (lf 1062946280693858444) (lf 1144039658134208558) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1135033558257041510) (lf 14698569923) (lf 14698569923)) (node (lf 138554908639412) (lf 8191327224318187470862) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12013707411) (lf 1008923970718318597) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 112155823800374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002650) (lf 1022408385884373028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178761) (lf 693636810013884438) (lf 3178761) (lf 3178761))) (node (node (lf 4093861909) (lf 810742498980167724) (lf 4093861909) (lf 4093861909)) (node (lf 104465954111648) (lf 9371909862027747311674) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305049) (lf 5682272791614206427148) (lf 15101305049) (lf 15101305049)) (node (lf 3391821) (lf 792718200839471130) (lf 3391821) (lf 3391821))) (node (node (lf 125906229502117) (lf 918833285130780718) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1144034160575987796) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 5903624714399380570126) (lf 1958091) (lf 1958091)) (node (lf 3424633) (lf 8191327234213792120864) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10403029131) (lf 123154228576310) (lf 999920078051590232) (lf 10403029131)) (node (lf 97318323159184) (lf 837768494790950964) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 1022435872064864268) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 8191048004439824875540) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 1035947769988956250) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 981902372551442486) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709890977997) (lf 972878681226281016) (lf 123709890977997) (lf 123709890977997)) (node (lf 3490079) (lf 7674566193072293806102) (lf 3490079) (lf 3490079))) (node (node (lf 6375612439) (lf 8264979109117012951084) (lf 6375612439) (lf 6375612439)) (node (lf 97926681079912863791333380) (lf 9298194943326812946490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603340847750594628) (lf 7969687071156861091852) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490135) (lf 1044939577489866778) (lf 3490135) (lf 3490135))) (node (node (lf 126455045701766) (lf 138546787041326) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793800333) (lf 8265123247394833252438) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 7674521152677973508110) (lf 8389500973) (lf 8389500973)) (node (lf 3441023) (lf 999889283538452516) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204363) (lf 1144008872412823596) (lf 882802288551755824) (lf 1204363)) (node (lf 3959808043) (lf 119852807913518) (lf 3959808043) (lf 3959808043)) (node (lf 999913480043151502) (lf 8486511200076538052698) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315529777) (lf 7010483402019495477262) (lf 7315529777) (lf 7315529777))) (node (node (lf 3154255887) (lf 1144016568389681159) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 9371909858729212428340) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 1022435872601735188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548161054703836) (lf 7010510426915794632724) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416393367) (lf 1135033558861054054) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 1144039658134208566) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 972891875365814352) (lf 8523604055) (lf 8523604055)) (node (lf 3391797) (lf 7674701301061115166742) (lf 3391797) (lf 3391797))) (node (node (lf 270361) (lf 8043744281021662281772) (lf 270361) (lf 270361)) (node (lf 5436416069) (lf 8486484170782192386124) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 7010510422517748121612) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 7969786161343779700768) (lf 3424613) (lf 3424613)))) (node (node (node (lf 122887) (lf 138547391594542) (lf 999903577189630012) (lf 122887)) (node (lf 90673421184014633310388236) (lf 1035947767908483118) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1008921229187940496) (lf 9371972933313251541088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 855761998687207438) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 123154228576340) (lf 11879456911) (lf 11879456911)) (node (lf 1098977826827436180) (lf 1144013269855305780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103971162662587912732344344) (lf 1022435873004388378) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089213) (lf 8191210134026410508308) (lf 2089213) (lf 2089213))) (node (node (lf 120409073868947) (lf 94563637510188) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 1008908577555513402) (lf 8523341879) (lf 8523341879)) (node (lf 53332689952801) (lf 5903624713299868942348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 6789122479731647971354) (lf 3522875) (lf 3522875))) (node (node (lf 55528357437477) (lf 9371954890327439704108) (lf 55528357437477) (lf 55528357437477)) (node (lf 5167996939) (lf 9372081008709192351820) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 127552744554508) (lf 909355) (lf 909355)) (node (lf 3457393) (lf 7674701306558673305632) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1253509) (lf 98964099989511) (lf 999920076306759742) (lf 1253509)) (node (lf 34637904994319) (lf 138546787581998) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369429) (lf 138003205611608) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 5903633724897170210836) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1035945571099918422) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1035940071326974006) (lf 1515577) (lf 1515577)) (node (lf 122610379350227) (lf 1022413883576811558) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 7674539171474529533974) (lf 3293449) (lf 3293449))) (node (node (lf 4093911053) (lf 94563637575724) (lf 4093911053) (lf 4093911053)) (node (lf 13356277955) (lf 981886981401952314) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 675616913946230796) (lf 15101304993) (lf 15101304993)) (node (lf 3211601) (lf 990893083426488346) (lf 3211601) (lf 3211601))) (node (node (lf 8412526040113556504708) (lf 98964099989550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 1135030259721961556) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 7010429358823966933006) (lf 2056363) (lf 2056363)) (node (lf 3187075) (lf 1044957170078826528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 125353251864630) (lf 11476787339) (lf 11476787339)) (node (lf 3557187619) (lf 7896125296833490157620) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1022408384407977998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716306915384) (lf 6493974571253223391252) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 83573018345606) (lf 1144034160575987717) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550665770) (lf 1135024762163740726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520908) (lf 124807857881148) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227941) (lf 1044923084546768918) (lf 3227941) (lf 3227941))) (node (node (lf 1812127759) (lf 9371783753541599313964) (lf 1812127759) (lf 1812127759)) (node (lf 918844288368394372) (lf 9372080998813587701818) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132901) (lf 6125039685380314759180) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391835) (lf 999920073890840602) (lf 3391835) (lf 3391835))) (node (node (lf 3825541159) (lf 963872580610506798) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 9371927891819419615318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 1044917586451677198) (lf 15906676909) (lf 15906676909)) (node (lf 94566925844524) (lf 792724797909237798) (lf 94566925844524) (lf 94566925844524))))) (node (node (node (node (lf 1597587) (lf 102263507337262) (lf 990896383437815856) (lf 1597587)) (node (lf 12550774955) (lf 8053751854) (lf 12550774955) (lf 12550774955)) (node (lf 1071978770662473870) (lf 1026940569861783642) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 202317387923504) (lf 7969714093854136991758) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1140973581) (lf 1035940073541779532) (lf 1140973581) (lf 1140973581)) (node (lf 11363464596172608782372) (lf 9371927873127721943092) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076798002144061472918) (lf 1022408384944848918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529086) (lf 828743699323617300) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 138546787581957) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 138546787582006) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 1022439175700070488) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 963864886311043116) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399367) (lf 8412724216084984234060) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659625) (lf 7674638245168773726220) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359079) (lf 7674674284960909033504) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1171591) (lf 139646903238702) (lf 120960238354492) (lf 1171591)) (node (lf 95119232770189) (lf 1026943867054456878) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 1135030259722158176) (lf 5704933443) (lf 5704933443)) (node (lf 2056403) (lf 7674701296663068655630) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 9060679764) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796951) (lf 963872580610506806) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687688) (lf 1022413883174158368) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162371) (lf 990910675210141716) (lf 3162371) (lf 3162371))) (node (node (lf 119859250946194) (lf 1135001672419229740) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819308705) (lf 1135009369000935482) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401457250336) (lf 6789068428839538032652) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195205) (lf 7305631313796454940698) (lf 3195205) (lf 3195205))) (node (node (lf 95119098552483) (lf 9371972904725949218860) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758980291) (lf 117655797940308) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 7969930265536739541004) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359091) (lf 7674728328156437577760) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384593) (lf 1144013270459334708) (lf 1044953873959813188) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 98961684086836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1531272257522515988) (lf 1022407284762116108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800631) (lf 7969669061156398088212) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1135024762768031830) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 117653516222518) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 1022425978204897318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 1044919786011836438) (lf 3277077) (lf 3277077))) (node (node (lf 1279055281669750796) (lf 1026915279751790636) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 14161633475) (lf 8486511182484352008250) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 8191029985643268849676) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 972862187813437466) (lf 3391829) (lf 3391829))) (node (node (lf 56628540153895) (lf 112155286749230) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531337228) (lf 1135032458745249876) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893029) (lf 5903633721598635327502) (lf 893029) (lf 893029)) (node (lf 3416479) (lf 7010555471708161441828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7453250302387237781643) (lf 138547391594550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 9371864822732938641460) (lf 3959840803) (lf 3959840803)) (node (lf 122610110882003) (lf 127558583697422) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007675) (lf 7674566191972782178324) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 1035951068658057312) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 1035947767908483126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 14764761148) (lf 138553297944780) (lf 138553297944780)) (node (lf 3440941) (lf 1044926383081701398) (lf 3440941) (lf 3440941))) (node (node (lf 6375563279) (lf 8412634126500250615852) (lf 6375563279) (lf 6375563279)) (node (lf 1026932878649892996) (lf 1026932871938080844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 7010483400919983849484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539291) (lf 738678303845810208) (lf 3539291) (lf 3539291))) (node (node (lf 11342766245) (lf 1135009369000722478) (lf 11342766245) (lf 11342766245)) (node (lf 14027415695) (lf 9298167937122211463254) (lf 14027415695) (lf 14027415695)) (node (lf 1135037413527748780) (lf 693632411967373326) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 94561624227847) (lf 7010591501604692099110) (lf 94561624227847) (lf 94561624227847)))))) (node (node (node (node (node (lf 1204357) (lf 1008900880973791237) (lf 990896382766727206) (lf 1204357)) (node (lf 12416524453) (lf 1008918473160097838) (lf 12416524453) (lf 12416524453)) (node (lf 16040730767) (lf 1035945570093285462) (lf 16040730767) (lf 16040730767)) (node (lf 8523735143) (lf 7969687072256372719630) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835723) (lf 1008908577555300357) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824099) (lf 1035926877187506228) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1022418280415428628) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 738671706776043540) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 1135030260326170720) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998013082) (lf 1035951066443415606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338139) (lf 1022439173955239998) (lf 6510338139) (lf 6510338139)) (node (lf 3408175) (lf 7010591492808599076886) (lf 3408175) (lf 3408175))) (node (node (lf 6375858191) (lf 981879282807242796) (lf 6375858191) (lf 6375858191)) (node (lf 15503777987) (lf 8043744298613848326220) (lf 15503777987) (lf 15503777987)) (node (lf 135805726957799) (lf 1044923083875680268) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408225) (lf 7231871362397781671968) (lf 3408225) (lf 3408225)))) (node (node (node (lf 303109) (lf 8926167086) (lf 855785088431390776) (lf 303109)) (node (lf 1417261) (lf 1026938369496236078) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 9371981937213971415130) (lf 6510223433) (lf 6510223433)) (node (lf 811059) (lf 8191102044336818536462) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 117656670355540) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 9371954894725486215220) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1022439171270885398) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783967) (lf 855765297222090772) (lf 17114783967) (lf 17114783967))) (node (node (lf 1269787) (lf 1144052852273938437) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 8265060181606887161914) (lf 4228341815) (lf 4228341815)) (node (lf 140202699612375) (lf 6124958620587021942796) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277113) (lf 990910675344359446) (lf 3277113) (lf 3277113))) (node (node (lf 11476967587) (lf 981879284820557868) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 9298185946023162839116) (lf 15638012101) (lf 15638012101)) (node (lf 128108407095464) (lf 828739301277106188) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391851) (lf 855771894291857440) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598057) (lf 963869285229969460) (lf 122060555403324) (lf 598057)) (node (lf 1062946280693907620) (lf 1035953265466703918) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 1135032458745413732) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 7969876223440722624526) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422773267) (lf 139647037456468) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508519) (lf 102262634922038) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 1022435873407041568) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 5903651740395191353366) (lf 3449251) (lf 3449251))) (node (node (lf 2214813709) (lf 8043591158634331406380) (lf 2214813709) (lf 2214813709)) (node (lf 1515697) (lf 8486466146488078221370) (lf 1515697) (lf 1515697)) (node (lf 15101321433) (lf 990873291277369356) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 1044923084815204378) (lf 3260743) (lf 3260743))) (node (node (lf 99517413531813) (lf 9372080991117006307372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 1035947767908483156) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 999920072951316492) (lf 1941675) (lf 1941675)) (node (lf 3252619) (lf 8191291205416773091360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454317793767374980) (lf 117656670355510) (lf 1044953874765119568) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 1144013269854765108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 855760901658624012) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 7010456383720266088468) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 1144031961552699399) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289616048152) (lf 8053751862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 127558583975984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 7010483406417541988374) (lf 3522845) (lf 3522845))) (node (node (lf 6375612443) (lf 837764094328520748) (lf 6375612443) (lf 6375612443)) (node (lf 55531042054213) (lf 9298185936127558189114) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 693631312455745548) (lf 1859779) (lf 1859779)) (node (lf 3359063) (lf 7969849208440028119066) (lf 3359063) (lf 3359063))) (node (node (lf 92370185240710) (lf 125351036895278) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960662733) (lf 138546787582036) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 7010438366023221690382) (lf 7315693645) (lf 7315693645)) (node (lf 3359103) (lf 936838887815741476) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 94566926450732) (lf 828759092486406192) (lf 1204359)) (node (lf 1400875) (lf 1135019264605519918) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 1144031961552978006) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 6493974567954688507918) (lf 1958119) (lf 1958119))) (node (node (lf 918828891447050372) (lf 1135009369605242938) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538930286643) (lf 8265105214304626065460) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 1022425976996937748) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065690684) (lf 1044925283435839508) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5973155865) (lf 125353252028516) (lf 5973155865) (lf 5973155865)) (node (lf 4094124085) (lf 1035953265466703926) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 1022435875957178438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 120956345876502) (lf 3260721) (lf 3260721))) (node (node (lf 10551960982613844475918) (lf 94566053740588) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4899528773) (lf 963882478497087564) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 7674584201973245181964) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 792721499374354464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 123154362794030) (lf 8191291218610912624696) (lf 1351813)) (node (lf 33538393350157) (lf 1144031961552699438) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206733) (lf 8486529217773582450784) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 119855693643860) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319140) (lf 9298194940028278063156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865689) (lf 1022425977399590938) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114587327) (lf 999880487445430292) (lf 17114587327) (lf 17114587327))) (node (node (lf 3959644171) (lf 810742494416715820) (lf 3959644171) (lf 3959644171)) (node (lf 8523341883) (lf 9371864826031473524794) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 990869992742436876) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 1044957169407737878) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 8486511174787770613804) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 972854491232043020) (lf 892971) (lf 892971)) (node (lf 3375473) (lf 120957016965152) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384583) (lf 1026919680013271092) (lf 1044942878440718398) (lf 1384583)) (node (lf 26941189349415) (lf 126451891093550) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569875) (lf 1144040757646000230) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 999920073085534222) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1008923973201428566) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 963882476215304246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 1022418281489170468) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 4093861901) (lf 9297969755648862617644) (lf 4093861901) (lf 4093861901)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 5903633720499123699724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440973) (lf 7010555466210603302938) (lf 3440973) (lf 3440973))) (node (node (lf 6641602578041397330052) (lf 98961684070446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921925) (lf 1026943867054456916) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958059) (lf 6124985643284297842702) (lf 1958059) (lf 1958059)) (node (lf 3449251) (lf 1044953871543894048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476770955) (lf 123151745204231) (lf 127558114541656) (lf 11476770955)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 120955675107340) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161144) (lf 1044919785877618708) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 5838921751) (lf 119855693889626) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1008923970718318646) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1022435875017654328) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522847) (lf 7969714098252183502870) (lf 3522847) (lf 3522847))) (node (node (lf 4228128783) (lf 8412553061706957799468) (lf 4228128783) (lf 4228128783)) (node (lf 125907571876035) (lf 9371981919621785370682) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603340847750594596) (lf 990876589812301836) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3227993) (lf 8191291202118238208026) (lf 3227993) (lf 3227993))) (node (node (lf 1384489) (lf 139646432886830) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 8412697199984778100822) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 7969669057857863204878) (lf 7315497005) (lf 7315497005)) (node (lf 3473791) (lf 1044942876695887908) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335435) (lf 98964972404782) (lf 120958090706992) (lf 1335435)) (node (lf 3959775267) (lf 123151745450030) (lf 3959775267) (lf 3959775267)) (node (lf 1071971074081079438) (lf 1008926171352268890) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 202317522370640) (lf 7231844330904412749838) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9961448974183116652550) (lf 112159246417996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 8265123228703135580212) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 120956211978260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 792714902304587796) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 1135033558995271782) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 126451891093558) (lf 8389107771) (lf 8389107771)) (node (lf 12913288357932669026390) (lf 127558584238160) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3424565) (lf 7969849206241004863510) (lf 3424565) (lf 3424565))) (node (node (lf 794657) (lf 8265105209906579554348) (lf 794657) (lf 794657)) (node (lf 5973286981) (lf 981896877006602316) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 6789194529629104635916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 990888685782564896) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 138546786975751) (lf 127556100014140) (lf 188423)) (node (lf 90673421238059478307651596) (lf 119854821228590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1035951067651424352) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 120955809005582) (lf 2023635) (lf 2023635))) (node (node (lf 14026940559) (lf 123154362794068) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296204436) (lf 9372080995515052818484) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103972048137830297584074776) (lf 124809334964250) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089185) (lf 990906277163565076) (lf 2089185) (lf 2089185))) (node (node (lf 120409073868939) (lf 963864884029014060) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 1026922976333430842) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244349) (lf 720660606801412122) (lf 3244349) (lf 3244349))) (node (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521091) (lf 981902372551442516) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 990896381021896716) (lf 811083) (lf 811083)) (node (lf 3482023) (lf 990896382364074016) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384581) (lf 98965107179572) (lf 127558114328638) (lf 1384581)) (node (lf 34637770711055) (lf 139646433427502) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734814781461) (lf 1022398488668962828) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 6789077440436839301140) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 117656670634070) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 112158239719478) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350219) (lf 1022418281623388198) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 7969687076654419230742) (lf 3326217) (lf 3326217))) (node (node (lf 4093812749) (lf 963864884029079596) (lf 4093812749) (lf 4093812749)) (node (lf 13624713411) (lf 9298140900131284402234) (lf 13624713411) (lf 13624713411)) (node (lf 15101272273) (lf 7010438364923710062604) (lf 15101272273) (lf 15101272273)) (node (lf 3244369) (lf 8191183115727181119514) (lf 3244369) (lf 3244369))) (node (node (lf 8412526040113757855876) (lf 1135006070465789998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124497688531386436) (lf 1144037459110920276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 990873291411587086) (lf 1663147) (lf 1663147)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624270987) (lf 125351036895239) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 8265060178308352278580) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1022413881966198798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024123) (lf 6789122476433113088020) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 1144034161046044762) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 1144031961552699446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155916) (lf 124808529051708) (lf 123160135155916) (lf 123160135155916)) (node (lf 3309861) (lf 7010510428015306260502) (lf 3309861) (lf 3309861))) (node (node (lf 4228079639) (lf 918828887621337132) (lf 4228079639) (lf 4228079639)) (node (lf 8412634141899923931268) (lf 963882476215369804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 6493974566855176880140) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440987) (lf 127558114033690) (lf 3440987) (lf 3440987))) (node (node (lf 3288670245) (lf 981886979388424238) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 8412724221582542372950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 5903651735997144842254) (lf 16980484301) (lf 16980484301)) (node (lf 810742499852582956) (lf 990888686185218086) (lf 810742499852582956) (lf 810742499852582956))))) (node (node (node (node (lf 1597603) (lf 102258474074119) (lf 8191210149419573297200) (lf 1597603)) (node (lf 11611234443) (lf 138546787287086) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 9298185953719744233562) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 990879888481452046) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 1135019265209892940) (lf 2214731791) (lf 2214731791)) (node (lf 11363464596172608782356) (lf 8412724202890844700724) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798001593970114710) (lf 124804636573718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902398014) (lf 7010591491709087449108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416458905) (lf 138547391594616) (lf 12416458905) (lf 12416458905)) (node (lf 8389107757) (lf 139646433427510) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 127558584303704) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 7969876227838769135638) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 9298122878036193493036) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 8486511192379956658252) (lf 14564270279) (lf 14564270279)) (node (lf 128108541542600) (lf 7969786150348663422988) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408231) (lf 7969822190140798730272) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 139646432821255) (lf 999913472794427452) (lf 1237127)) (node (lf 97318390243469) (lf 1035951066443415598) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1144037459111116896) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 7969849201842958352398) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 138547391594580) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 981886979388424246) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159866687640) (lf 1022418281220735008) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195139) (lf 1044953870738587668) (lf 3195139) (lf 3195139))) (node (node (lf 119859250946186) (lf 1144008871808188460) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564857) (lf 1144016568389894202) (lf 1564857) (lf 1564857)) (node (lf 1585320401054597152) (lf 666609714691473420) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342661) (lf 7674566195271317061658) (lf 3342661) (lf 3342661))) (node (node (lf 125905424130211) (lf 9298194935630231552044) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698520779) (lf 1135024762163740756) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 990906276626694156) (lf 1958125) (lf 1958125)) (node (lf 3391859) (lf 7969876233336327274528) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646737) (lf 102263507337270) (lf 1044957172494745668) (lf 1646737)) (node (lf 1450033) (lf 981883680853508148) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1022408384273760268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 990874391325884436) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704458261) (lf 1135024762163740679) (lf 5704458261) (lf 5704458261)) (node (lf 66524279136281) (lf 119852807913526) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 127558583894054) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 6125039690877872898070) (lf 3162391) (lf 3162391))) (node (node (lf 1279055281267048460) (lf 1035922479140749356) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 8338874188302428700867) (lf 1008908579166224442) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1044917586317459468) (lf 827491) (lf 827491)) (node (lf 3424597) (lf 120956614311962) (lf 3424597) (lf 3424597))) (node (node (lf 56628540137507) (lf 5637586990) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 1144039658134208596) (lf 114912724082829) (lf 114912724082829)) (node (lf 1024109) (lf 6124994650483552600078) (lf 1024109) (lf 1024109)) (node (lf 3441021) (lf 8191147092427720228900) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 139646903238710) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 963869282075836468) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 1022401787740766228) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 7969714097152671875092) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 123153356161029) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 119854821228598) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295948) (lf 15235514428) (lf 138553499295948) (lf 138553499295948)) (node (lf 3457325) (lf 792716001816215574) (lf 3457325) (lf 3457325))) (node (node (lf 6375858203) (lf 918828890037256236) (lf 6375858203) (lf 6375858203)) (node (lf 1630279) (lf 1035940071327039564) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 6494001599448057430048) (lf 3162463) (lf 3162463))) (node (node (lf 11879653543) (lf 1144016568389681198) (lf 11879653543) (lf 11879653543)) (node (lf 14966988999) (lf 9371954913417183887446) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999)) (node (lf 837764097616855084) (lf 1044936279760240678) (lf 837764097616855084) (lf 837764097616855084)))))))
set_option maxRecDepth 524288 in
private def p35220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40b418f894d043a0c0c31c8287004229948b187850d961ba40c580ef058a2a448049103071206b28b1c1fb0a7a14ec0578399021e43be02490ef05cd0796191910d024e2acc33b8aa3093a0ce455a8343068a275430586a10fce1fc436586c90f0a1bb40cb81e4a2c3133c8adc5ad0d1107967cc853d031a094c20f80931f16079420c510da21a456c19c8ab4a2b744341918ab3075e049c33b849d13aa182c35087eb0d8a1dd4267915aa21b2acc24e9161156a443433b91630ee61dd436586c50fb21fac35085a90d11458e1d7812720aa133c26e8a98a2c3175c2e686850d6218e4181515f81a203ea8aeca6522b3180c86750878d2e1aea77bc4a308e92ab635a8ab2897f0b5412f834c897b12f403184be893b2ab455a849d0a1a2a8a24ecaad156a127411182210bae173c280868510ae214c2898515210e2a64548813500420e1420e841308660262556c49d0b9e1a145568a9906721404358866522b22a42556c49d13aa088c11085d70b9e1404342885710a6168418081350d6219943318a6501f62a4455681ed01de0cc40f08ef6a2b70f1454c51598a06451a24ed1591522127455a850b228d456624e8ab50c22127455a86650a02455e34283390d6145360498418a28f1adc551449d8d0a45348a38302892f127431b8496a2ab182c33c865d06661a728a3c6430a2a2a4414482870c72140442b8853228e144c2868a99154604dc01083850906127c25d80f4a29b45348a351518f9e1fb21e3c3c7078600828a6c51515220c8c280868510ae144c2868a9915460f1409b844709c613bc2768ab314f617ac8a69151155a452e33c914aa2a744448a751518716107420980b70131453e33c86590c0e1a728a6c6790c1e2ab48a5c65921f644628a4c20b0b4516162b08584a28f1a14843c5010a26145454c9087152145162b2860f0716199c2cc5143877644728a0c20303fa15f23d2c5bd0fb21fa43d2477b8d921dea89fc7dd0ee944f61e59138a27701ec09a91398792008289bc3c1077a008289ac69b217b42f43ba5133803a04ea1aec64500f60d7406c8020a26317e4123512f8f421fb2896c6210d3544ae2b38569004144a62fb868b15651d463db8750a217442c34d5127a21a180c33c910b0d39449630c91238fb61f743d85121a0f61eba88fc5e32226186438287e90f5d44762fd90eaa2370d0c12351198c06445e33c869c835b06b40f651158ac617d487541e58c222ad40f2910d93aa43de1998a6483cb16fc88681e51566173c87b85ed2229444687887e6a1ef16fc88681fd03ca2acc3088ab5221619dc0ff85ff0b9e1a743f386cb0fb21a2c123831f129907960f288570c1e07b20f2c1ad221a2754532911103ca2ab432f81fd040643dc554855f0bfe076488b85830e131c243d0c7cf0f41444619183252221445e88685ff0b9e16fc0ec9113222b3ef44a651138422098412c511194da172e2e785cb06051e9e3d385bca21f107c30d510d90ae183c0f5510b8cba2992884c5bd0ef21edc3d5510784f20bd2882c21504f20bf2881c857092a127c08bc11701e944062ef90ff8cee1a2287ec51b154543de2e485bf21ed1a6e33c869aa1f71f9c87cc6cb0fb21a2287bc6470af943d63b987e90e9543ce3b990f18fd21f62385c7b70e15079e02081e6a1df1c9c369c7ad0da50ade01781fd034a074a156c2ad0c660ada067c44709c9033606780cd0c893f3e1408302890718e4321849488fb11f424186449f933f3c1cc8fc8a1db06940e84fc3a1d6176434181429f7b07fc0fe82469f773eec1c8838f1f793eee7e183951f7543ae342821d0bb143a630790e787761762872c0cb01c9438e0fd82e4a1c304e409d830109c21762246c0cb02360392243c48d090e191286fc0430742019a86ec5650d02198c32250db81960aa407250d98116023486bc5fb048d435619f83471f21022e015808a8de71f5c37950d383fa01040d281e88e831f543a050d1843a092c123830900da02ec04650c7836e0c6486350cf8cf2197419a86a4a19b0eac033468fa19a1a3c3ec86cb0e561ef417a85b90c5543362d585af0c560bd4865c7c10f9e1cba864c0c901d14276341851b2139431e1b480810abe15c43ca86c70dfa1d3c11c85bb07b543163f4872aa18719e413c865d05fa425c34e50c1a14a14e285fc7e90f0942f636287eaa177190c27545a18b4213aa85cc685043a0c1a396c6790e5a1ccc36286c90fd61dec34d85b3099d08e62f78238a16f17e412450b585020ad2859c4a30a7115ee2b1857aa1630c1418386330b8e1a52857c683210d42b633f85f7077e1a5431884e8a15719e4197812b0626084c17c50a9863206dc0708e86a14f04cc17e50a5a0f61e12851c0ef031542861b88020a13f1a0c2238525213b0f14271509b8d06111c29283c509d542662f6831b0d15424e28686790256424c36587d90d19425e3f590958fba1cb2849c6790e561f9c17b86230d3d08e60408238a12309cc17a508f874e1692846c6790ee61dd436586c50fb21fac34485a90d35422e0998215099a18a417e5089832e14ea843c3c5088e13aa842c5bd0fd61e9e3ee87a6a10717ac345508184f20bea83fc67b0876132a83ec67b02660be283dc7e90fcd41e609684cea0ef13a43218308a0eb02040ae507389d21686226844f0041167e2cf80650b41) (ReplayFast.packedGroup 6 0x43c634590f122f54656287869aa327359c6bd814b1e6d359e0a281511acd464623f8644a31f19f410a832505e91e5e14e87198f2e1edc38c46fd8f2a1f3c37e50cba19618aa382c7e90e0946360db8cd0a31707c466f50f5a1ea0f5a8c4c7b70f2d461e30385808da31f1c3688048a253012489481b8a30b1e543e787de8dbf1f5436f47bf8fba1efc3155183859e1fb4390c7cf0e411f063e787c10c551c563ee8714a3031a8439846d98fae1b628bfc31506221fda8adc0c100cd451e3ad845ca2531bcc367471fa12a1c7a369c0490da61dc23b7c76f0f8e1d5a37ac7c70de904fe488891300cd04f609f80150279449e109831505f1442e8ad907e8fcf0be43f384d2a20f07dc0dc50bf8d0618441e286b10c6e138a858c1970a792aa61448287226d253633d82790266429c26687e78e6a1cec3be47ab8cfa0ca48b047a38a7a1dce85f87728d8b1984362476b8f9e1daa3a5c73b0e691a863db87a28d1319f419491068b8719f413c832705e906b60d68ab50d4229b433c85db21621f9c3f487d90e9642c43f387e90fb2442c554855f0fde1edc3d581ad156a180c2e18a990d4229b433c85db076616f4109894d0bf21a22885c1ad156a1a8453685f10d131a2455950b1835a449c55a474b94f617ec2fb9129129a0c5455945c3835a2ad48a385f9129a180c2f88aa90bee29ec34985db0b8a170c544836921621ae455184230e961fa43f3910b0a021424271917d888e2a423a5c55f0f221d2c2b8823107b942c65548a7b15120da42e285c310a640e41bd837d089a0e8c27190b12079451e0d68ab50d4229b42ed8ab30d121f843db8797228e25342fa85fb155229ec2af8a8906d215b28a3c1ad156a1a8453686890fb21fa48a3517b8fce1cac34ec6790d3a188c17a51478e5606b455a86a1215629b24eac65b0a2a1a6a0d6caad13aa2a6429481ad14da275454c8317228e29928bcc7870a75451e33e8279064e451c21b84471522198434751478cfa17142e184eb024e1a2417b9079a18a1f624ead147035a29b435a8ab30d121f643f487730e561f7c3e787c10cfa41e44a683150426275453d85f31552157c87c91790a0214ac5488133088213328bcc67d0b8616fc358864f0cca29945488279088218aa87cc32320f927560d68a6d0d6a2acc34487d90fd21dcc4ea5079835a29b435a8ab30d121f643f487730bf629ec4eac3b309391a2633e86888d97110428184ca893b19f40998507099d06b64ea8a99025a171c4ea8a99035a14ac54884410b8a1b2c5598677093a176c87c84cc8d971a8455a86cb0d662a8a365c9d515321a8455a81ad0d961a1435786ab0bb2190418146cb8cf612742ed85f70bf229ec4a683b3084602041ec874b0d961dcc83c50fda256176287bc7dd0f0d27560d686a10a522ad23c6c6cb0fce4572363c6590c0e1a6a362c0ef05a51a8e3c686a28d43275435086c50fb61b1a858c42321f9214675981531f6d1b1e24e90f70c1619e44288a9921622a4432d86a50fda1b1c3b5917922f62acc5448a6501de1ae423a84a3154545ee33c917aa2f3214454c90b1152210e454446898bb61a22858c5250359214642881270cf2127485886a1a1ee182c33c849d0fd61a828bac3bb07e1214624e90f70c1619e435087eb0d8a1dd48bc8a9910a245d28bcd0f70c1619e424e917915661a843f386cb0fb245ee2ef8688a2f3214c42b907709de2a8c544819721ee182c33c81ad093a1a843f386cb0f0a14ec2518525152141de3429073061241dc1438289227945de3698048a0e71a142eb8221044641ca392c7c70e491ca63c18728a2eb04b42665173888211d28b8c6cb0df545be301869aa2db1eac2de51398d0a190c1438289227213aa87dc44d004106b60d6849d0d6e1ae455a8ab30cf2180c2ef90fb2215458e36287daa2a31adc55a512d8cf61e3487c86a2a20745443b550f9a1f21dca85dc7e90ee51a8e33d84cf099a16cc89641ad8d462a64096867b035a127488186b5156a180c35087eb21631b143ba84cd10a310ec54446a39546065c0d6849d10a642c42788a7b0e9a1a8c4a6808f0102361488183451b711d363428137079642ec8b246a3843a42c40d6869109e229ec544874d1546065c342885710a61a8c3208643050e0a240108a650792176427585ff05fe214442ac6b5156921465518197093a2154428910b066a1f9c7dc86cb06960d243c2901f22c640b2351c21d093a1a1442b885306120c0c09a84db09ba0c8c8958fc30c8a17fc356864f156a1a8c8b5c7e70d961e148b4c4230a79459e33c86a0a2cb1a1411181370611443602f806303391d365518197035a12742ed85f90be22534554808106d2108c1ee874d0d8a1e1c29e50b19546065c24e8fd12206341e1a2905483cb1a1485841ada20606b45518ab30cee127442a885106720d0c1a2833f156a29948b087e70d961e140cb8f9922c63e8a0d6c1ad156642e44a685ed093a19dc3428307060a173c31c86b114ca2ad487d9160835b12745598127035a2a643c681e522064154683910d0cee13ec81a831f129a44742ff86110d422ad28b0c65d0d3d1e3633b87e70fd61b2c36287d90eea45820d6cab303ca440c0d646c98d921e32881c9d5066229920d6caa3032e04d409b8127093a1a1442b885310aa214482a8fb909b60d2c1a49035203e)) (q (ReplayFast.packedGroup 6 0x16c262522f86724882916c5ad21fd48ae13982faa453196c251869f214a14ea840c32f2101489e10e8302a44b0a0432252238bca43fa8dcc47523721332910c21d1f9d487e037808aa43b0704123521b887642328b6c3bf22d94866372815ca42f0e2c2095211a42214ea906c35906e9423636f908d09961fac906521582ca14ea351c12d0d45484e253853aa207440c23a473b8e761d5a908c7870f0a458c83d90ff0b521a6a907d07b099648362d9869aa41746242b652098ef61332903c7eb2403458c87f45978b22165c2df91412402079a902c4a10cd9480e888868aa40306942be51ff83b20dfc2cc51fd8d1641e417b43d78bce128c21c836908b60f5c3a88760a3f704ac8db462b8eda18aa8fcc60d0cc60e7c1d68590a3ef183433185990b22080c2d3436d8e7a0db28fac20303cd12e603190af070612e48858496a3e744fc26551f1863a1a2a39cc36b0e7201228f7c7670f9147b62f983730af547ae3df87eaa3d30b5415751d38be2474a8f3c073013147968b187caa3c703448f0c11501e9477e10685a4a2f31b7c8bc51dd89561b7c3e58670a3b71dac3bb47118e221b3a8ecd1cb099d475e18787cea20b179c88251d5839a0aba8e5d0f30d15429e0cb812d23951b7e89f9163214d03c607886df0d85474e323857aa3a3034409c51cf885e47361dd8412a0eb065c83a51cb899a1dce3b9853aa39315b48e3c45b238b1d8c3cc51c38bd643fa8dbc215236d47062f5917b21e643fa8dfc3c509de138a8dbc3170d16469683c82f8a30f03040ce517b88820ecc265516d89da138a8b0c4c50895449e149845ca23f09ac1348066a2271d7c3bb510b81a203d2883c4ab0cd9112e24b8495089603d2882c3690ad9436e253866ca1b3082c2d244738ed611ca20ac5cd082943561aa838ca1a31294336507f876641fa3f3c67d0fcd430e34290d0a1170cac845468f8cee1a3a03bc03d00ed2536193894ca14f19dc885509384c2447a2d0c6830b41424601590d8a1030c5c8494d678cfa429a3f4c32921851f7633c91b68faf19e48d247d582a6359a3e7c67d21211f362b091868f8f19e48bd47c58cfa449a365c67b0d951f0e01391068f7b181488947b7864a44123dac67922c11eb61a490d48f3b046c86d42f98cfa0be22b6c55f0ad916062b085808377009c0dd41b9804e06e21b6c02906d90dae014836a8107008c04140f1806e03c2071c02501c5025e01a809683c700e40f147938cfa42021c0c03b07011a7e33c869e8dc71f74371475d8fba1d723c7c7dd0f251b563f486d48ecf1fa43ce47478fd21d9a38ec7e90e391ba63f486e88e1f1eb438747458f5a1d1a360c7c70d811cee3e387448e371cec38d47038e761c0a377c73b0ddd1b9e39d86e68edb1e3c3b647638f1e1d8a3a9c78f0ea51bb63c786ec8dcb1e3c37247a98f6e45b23cac7b70f691e0e3e787cc8e2f1f3c38b475f8f9e1d7a39fc7cf0f291ce639c873e8eb31ce43ac47498e721d22388c7830e211bde3c186f68d7f1f5c35f473d8fae1cf235ec7d50d791dfe3ea877e8df31f5437c462b8f8a18aa36bc7c30c551b563de862a8b7b1ea42de40498dae0122367c6d500911b3636780488d871b3402440038d86000a360c6c100051afe35f8002a37b0da42f383db00fe092c0d985708e6b1cd439d87f30d4946ee30085838ac2160a3bac513065e04cc17b86290cf20be42dd86230b6a1a943f587dd0eea134a17ac67d05e90bf633e82fc85ef19f417b42fb8cfa0bea841c67721051a9633c86a4899f19ec26744d38cf6134a265c67b0995133633d84cc89a319ec268456f8abe15ba2b8c55f0ae1431e2f790c6822f00fc08b50bf8a5242fa0fec1fd03cd45062b19140a2630874898515f807e457a067c683019d3f3e3428fcea1db07f4876448d805a1232872c02d21c907a602081e883db01040f6438d80860e32358c6810d6107ae02081ea83a300bc0e844e78d06139a272c68309c90c2e342830a89d71a0c27544e38d06138a274c68309d142b627890ac811f00ac047408d805602320d8c56903610d7e2b3835e81d300b407440e7805a039a072c02d01c916662b28598a19300b486440f7807e03da07dc03f01f503e601f80f8813300f404c40918056024207ac03f01e903ae01680ea8afb158c2be45978aca165a2cac5650b29164e2b285928b2315942c841cf805e073a0ebc02f03ad074e01781d283ab00bc0ea437780620dda1bac03106e90dee018837a86f300c41bc437d80620df2181c68506050c163428304860f1a1418343098d0a0c2284cc677213115fe2b1857e8d2b19fc34a51ab8cee46aa8d3c677234d3ba60178ee8a373058429d51b7866e14548d246bd8d7a000a03bc09900ea01dc2ec51b589b204f2395c72b0fd246ce3e4866ca3630e342b3835b0c8946be2e98223044219148d6c449089600827facff5201e0b1477f51ab8cf619f45ab51a98bd206dc11951a78cf619e461651a58c12196435251a3828a05446b751a1877610628cfcec102a2371a774c04f0022074a70bce171dd205d479d519d9e863bc40ba8e1ea3370034007813aa33341ec3c850f78ac2182432f91988fb743dc3ed519983c2160a878c67721e145c68b8872a8e131c2412c51978bca1a2e33b868a8dff1edc37f468d8cee1a32848c215212145ee220850f0999) (q (ReplayFast.packedGroup 6 0x502e1438221060516462cc91f50b2150262bf82090af5501e2f983710afd50162fd824aa80704dc9355401823a43927f6cdb31fda08b480c53ff895619449bcd3790a754ff605991e6a1f7175c11090fb09c54fee1df84ed09cd44e63219138a7f3175c11082230b414fde32e9116a7eb199c8d753f3895645e29f8c7c90ce1460e1389182a0e7044c07b430b8c86135426f907306154fbe32a84a727db43fc9f5d1e50cd94fa61c592bd279e127c2cc811704064f9e00d81e6a7cb149c35853e3a762185a9f0c37f083e104a9efc6630672207a9eec11501f14f6e3b387d8a7b31f849ebc7950c2d4f5602d80f4a2af18448ab513989d60f2c89c53d3888e12529e8c1c1271d4f3e1c586670929465632d9194a79b17d412453cb80da0c1a874c56521d14f263f693c78f0619b29e2c74b0fe6445a9e1d3870add4f060778f0ca77f14648b653bda70e19b29ddc66d23de16029dcc7150f954ede88b85b505e94ed638b87830f820a7c22a8670a76719bc9d8c7830f654ebe906837506aa12529d6d1890ef14eae3a9879885270a4c36a53a984e21b523dcc7530f714e9e30193a58bc24e8e2118616a743084c17a539f84be18629cec6030ca24db488b539b848e092c135808ca73310bc8ba50a3866a428a8f4c7ef0fda46243c1856f0cde06cc8f453978c720aba9cad37d0fdd4e4e28c8494a72307340e290a127214e3e140938ea7230efc8b283f907e202f4045538fa16a0abc08d80e6a71b07342fa8246a7171e3c3d85319a6321fb29c4c56f0cde4e1e3c787caa417482c3e852bfa3124afa9c2d07b222d4e0e28693818fe21b2485847bb8e061eea9bfc24d0492070410f8020a6fb1e5430c537b86221a2a9bcd0a50d354dde1bf835ea6eb448434d53738366091a93ac5f524e94dc64f9936f8652277a8d7c685235d4db68908616a60710d405b841c81e7006c00a80f326054dae066935ca6d343a41c6536781aa034c322536580d602c404c5363803648d29b0c5bf0b9a0fd21fdc3fb0b8a0fca1f0c3ef07c217629afc28704420c229aec11901cd4d6e3ab842aa1cf0de41ba85f321cd4d662e385d707ed106e325857e882b105420d481f8c1a1ac240dc83f103e0ca440d5357818610d29aac05b09854d4e1f48434a6a318448d0534f8b7e17341fb534da69a12ac2538984a69b263c251899ca6970484261534981a2045a991c5df26454d1e2e285d7048d4d162fc83eb8c921a521efc3df07d617629a1c55708691b5e35086d6a68315e41bc533f81ae191299ec1a903a515de2bb81d2a67715e42d353398aae131299bc0cb01cd4cd62c785a4a66739ec0ab8fa6a66301b4046532f80f204ea34ec67d265a1ea439887ef0d394cb630f86272657445c84b82f4a65301bc993c0bd01194c9610281d2a647449487f5321878e4baa98fc20703a14c762bc837ca6371d743e553198f0619ba821c44108722f2a81dd043207614d47d65317a1961f3a98ac67b0cf230aa989c6570caa2bd2988c6d50f914c3e13c868ea61b46142b6530b8142027c7c95309815a028c70753078732345a982c6f70d9d408e7cb9021a04614dc8105303a35a1262980c659229e44bc3e650d58736435297fc7830fd94bf611f81d0a5f71a44323837907e14be6018802b07e94bde8b390a50a794bd608e80eaa5e70a2418452f18946038421c845ca5df02e404852ed822603e2975c60f0bb14ba6036813aa5cf01cc09d52e582ea3852971c717053d4b86070829ea5bf1b2429d52cb89464b2c77b52c7883e4b1a96ec43925054b6e251853aa5b3179c95052d787660f6a96ac0e108c14b4e328869ea5a30364228801902754b3e3c4853aa59b034407b52cb8a761d1c3c252c984e20b3a963c07f07e941f610a907ca58b06cc1b0857ea587194494e52b38efa1dec3a587f125654b0602d80e6a57f06cc2b752bd8c1e199c1c58590a5770eb42d352b9836e15ba95bc2710f814ad619b869ea5670cbc8b3869f0b6a188c17e52af866e4aba846c43b0ca24232958c3110f9d4abe3059166a55b194c3e052ab865608546b352a982660bea953c1b705394a9609692a388761332950c3690ae14a7e0e682b4a35f0a048d78fcea4ef09e419392768e4b42f4267470d8e1a1c9417351d58c96475294ed0ff2537444434f529984960fb42bf5297832e3e8a94ad1af06114a4e3338644a52310bc1dd92178c1e485a947c64b0af54a362db84caa517110494252898c221ac2943c5ed21fd4a1609684cca50703bc940c4a508e949fe252845aa4fb173c7e7527b822203d293cc281061149de3be877b0e961fc46b385b5219d49d60e6857ca4e719743bb877b0f821fc42d890cea4e344bc87b526f8ac2197c3e0526d85020c12935c223060d49a63f192678d924222932c31705ed498e18e868ca4c303bc78b525f81de129c78b525d81f6457c0698304a4b71b543ec525980ca495e03084c4a3bb195c8ee52558c5611d2929c0ef0cc23bde21c8ef6a4a303bc8b9524f8bae0922926c0ef0cc245ca4a6c2151299492e10081eaa4930174030819ca003078480050fd826e04d418090fca48f017c1bb435d8d5a1aa41ae90eaa48b43cc267524386860c0a920c6c90fa548fe02d8434a47b04ac17b523b85020ac291cc3c509c548de79481691c9948d608980f4a46707342fa857ea463) (ReplayFast.packedGroup 6 0x52ce03d80790bb152c60608434a95f0a0c01054ad803e07420fec1a503f952ae2d081350041456e089915a8e3f09e4169871f05e948963429224a95302d403b54a7a246186aa52d1f104e2496a9aac05f26a9528e302825aa83b17c4a0e50a39f9e19242e386948fe70d1494446efa1461bbc3f990cea92352441f843f387e60fdc2f99410a94317742b6549f888e149c271549d8c5a18e4158549b80320074226813909d1526605c949780da022aa4ac087043e01f2a49c2150fd152462fd808b07f5523e20a90d528b60eec3078418a91b0dd4a2d83570825522e0b38f4ca67f036499f5489847a1762a43c34f28a5521600a8098a9070f7c046546780520e548bb47498e9201222a7c0bd28cd09362a781210989091612285c7049952063a09452a8ff016c176547d802a022aa3dc4d909f10e061a78380a8f30e9c1bc547787420e32a09c1cf2826074aa3ac3ed0119048e09183ad098151c605c808ca8b70d541cd8374a8ab19942959288a8a70e441c0544f80d602c4046535b80da42427e4c0cb1f914d0e002800d00cd4d0606680e6a6770e4421542a5854a074a99ac06f00e2176292bc3a726811d0e058808a87fb0ff420385d88e7b0ea49a1436b871e0d3c1c0836b0e7a1d0a1acc35906f5020e1168082a31701840319334a19b0e9c99d472980721b3e367872905c9035624480d501ed3f2608e80e68e8b0834103857c80031d148bb80010701030e06190cc9a6700a41cb91768fab1f5469981491a7d3196324864703a531666328155029231627dec56f1a2f1e3c3cf4ccf9a3e14cc6914cad996a14dc6584c878ba632b2641cc83199e33ac14d8c8698f7027c63d4cad8496495c1244c8d8f2a1de263cd18b19a5206e40d946918f233d2632ccad028e319263cc5d30bf231e4646824b040a0922646c5f90ba631e47de81ef00c2017402785670ac618bc34a8d1706f251a440d8193266250841e684f307d23234262944f28b63f24a2a80ad0072326c08293258da24d6a63cc5f90c5e1a54a298c7900964c9499884f123354c96026800f0bf218bc2e986410ac615a4125947303a531e62b185f90c5e514c2e986410ad2452463c805b0176092c0e99337056131e62fc8d1728d2206c2e9945700ce31e46808153264931e62fc94530ac618bca34881b0ba6515c32085690496074c15880cb022244ac039946f18f205a464f546f82aa31caa2bc02f0056092a68bd469103601440318d171a02054c992933728ad4c96a108c9aa293174c32085630ad218bc1248247284251ba68bd469103633d66808149197132be67a8149195d206e2b185651a2e206c8a494711035495e2b185692649206e2b185f90c5e1a5440d854d1a2e4bf432094530562174c2b4824724ae074a97ec11d0989345e2b185f90c5e206ca2985d30c8215a402f806300ca345c97e8249048e02340e9801528e7039c15852fd80ca018c02f85630ad20d2c660947325fa320462d80e7019632ae0a78caaa8e733042e986410c5e092c157933125ea5166a2c8caa9a2f206c1d680650ac617e431794530ba619042b48d170562074c12394718696332a68bc5670ac617e43178695103633442e883a907ea15341d6806500c6017ca2986410ad24bd415792fd1a2e06741a64d17868a332a668c3a506f1206e2fc862f0d2a206c68b8cd0a8df0ac40e94d178696322a668c5d30ac6159ca31824890371ae435a8c8b06960d1432085d3060617e412382490aca158c2cf94530c5e1a542b4946f0562074c15b806503de33ec40d8cf30aca158c2cf8c9b0aca158c2cf82971a01206e2b285630b3e347c64685650ac6167c67985650ac6167c0878d0d19ce342466f8d17072e094440d82bf19a151be2fc85d3049251b605c941582320672668c0af2829032608880c901cd322e2b285630b3e332a641ccd119160a546414cd1852e0a64668546b99b20a5c6424cfb8aa2347267bccf70a6e33eaa29d45328d315942b1859ea8cf0fa40464c7fa8ce054c0a48c7ea8cf322c0a28caca8a70d24a295465814a02b46344c819982316c0ab8c80a8c70fb41bd4c8d804a00a46465461a8ae31940a88c8aa8af054ca2b545f801a012c04654538bf2174ca298347048e50e61549438a8bb345c29b8d1ea8b733640a98c84a8b30534640545782aa315a9d8d3b10c315156a24944f0a6e054c67d4fc99f92513c1cc8d1ea8a7332ca28cc9b02a63402a27ccf702a63242a26c5c90ba2512e9b28418a893325429b8c90a88f048c1cf84c4a73b17749ce5445823203aaa21c2f702b651063728732a82f11a4a0b543f819603a2a1ec09d22ed50ee872804d284150e62b18569194d50de8628712a86b00540465433807600dc65054318c6a18fc24d83ff093150be2dd84d0a85b08240e951c98bce0da48e4542b8a06110426654298ac6159c1bc542787c60e8c1bb5425888249baa10c02d2841508e08d80eaa6a70e8c05e83e50869347605e93528e231c441334d11807a010c20e4ca7840e074a236cd111a3a11b46535421819601b4895541f8efa1d2c17b541d8c8e1a52a0dc6030ca2445a93ac64b24e95066287850516852d065a08509169d1b4e36984b4a82f0e6429883810e7610aaa0ac6cf0e52438aa09c5f50af550461aa837889270f1420c448b8916124c322540f840207a2a06c0bb0115)))) (q (q (ReplayFast.packedGroup 6 0x568e8c49104ab43037422e559f8ca61602acec4470c89566e25d8124ab33007c1b89516ab2f44fc84a959589a216ec17c527f887249faac9c5bb05f5117e20d836108bd5646373815a88bf0acc06e845eab1f0efc1fc83f10a9202f4a4b93faa1a3195486847bb8f76186aac6c7cb06c21d7422d531b80c601842d3445fa636117a3cbc5e3036e4e242b786230f2d562e1b494a1238a11829c5d38b0c2d1c060ae86e50e01562685d84d0ab0f1cbc26895858b6e1f029cdc1cd2ae200649cd55158b2654542cc53b182961182884c5dd0def4ec4a74438987121662001c6f70005187e21d8605042a19f42f095572212187c313957cab0718343318592ab03129422e557f841e1ea2abec67d0eee1df43e0874b0b720bf2884c3b32211148e2919288aaf73f5471181831de9522e1dd948aaaf300bc0158244aaef12bc992557587a2186aab9c019003a04e2940c655250155c69199275074e0dd25d3c5e10bba2e9aab7c42f07760fda0a1c01d02854a7e325929ea56f195c95b556d9f2e38b40b48f02aad702042f78236a2134424aab55699d323d3c0a58d9aaacf3ab46d881511f5d55962528c109c3b3bbc0c18e1caac7384c77281831f6155860ab8faea9bb387c77881831fa152e6a6e94b91e2153760b681691c71378e6f18fa31dc6060c7084de3a9ba3c2c0b88de2aabf046c99b5279843a49e2aaec1711bc154760f0951ca91710bc20c5139a7f244e418450a1a91640627a8c64b21413a6e74d8f5102963682aadc5610da955663ca861a8ae30da42b89557887655428ded1890ea246f29c4c5dd271155560a981551a95554e2ee856eaaa30ecc268554fa66a023238ec2cf0e3a1f22aa6d3bf0275552e9cd806d049555269c58618a75b1b543c84571a75a15c2aa3c0bb012155162df85cd07e1550e1ab837aaa83177421d8369076615b49d684d0aa7f1f2c38a829eaa7b38dc7d781691e1d42862f9857b214215f2a9dd5172a3e0dd2899c019226554e6799814f1aed54de32a84a50ce154d60218389004154ce05e9496aa631d9c3d7552f80f601b41fb552d88761342a95d45b0af654a61d09520a6374c6c33655278906045e08b849eaa4b16942be552386ea5486a0485a50af5547ea8b8065074e073c2be551d8ca618042c191ef0cdd546e33d843b0f7d54662be908f0afd42860e290a0aa2f15fca0481cea3e74654220850f23e61faaa63c06d011d51ce27994c6a57f1774a7a941b04be1fbc95f8246a63f0a04a3980cb216a4c7c158547385024e3c0e88061040e51caa8ac3a10b4d1c8e10a827903c20b3412c870b0e454e5e3169396a43b086c90e5513864e2baaa88d1890f2a15bc1158618aa1f0b54337550da7ba03e4088c1110561542e0d99506aa13194432e8ae6aa0f17942b75505877e139a89ec643050a44f4275550380420e1c209550187960082a7fc44d0792138aa6fc3bf223949161d9924524450d6e00f835b29bd34cea7a941b04c609943f78d330e1600e401a825ca9fb1a2c2e1d0790b8534cea0d87ef231252843f6878329ea1944a7b866d021e34cc39390e28d47144c35154fb843a091aa7cd4f326bd53de98c941a8e13078438490f6841b08342d354f58c0617749ca941a8fcf144c09991670d3e16d42d986210fcd4efe22393bea9e7005c00d813aa3b30ecc8ec53b3a7661862a78c01704364e6a9c3c5e929d24e1c95c54ef81020c646c453cb811e01bc9e554ed95020ecc5394fbd8bba3ef487b52ff866653a497f941aa6f70c6c108826121321c0e8d487030fc9480e9019116a5634dec83c92b0a9d709cc187923ca74309cc18693a0a9d30b6ca73c6570cdd4c862b29320a52b1a1494a50fd8d0a43f2842c6792109536e2ef94daa9b3177ca6c52998be64a62a72c633244d43ee11190faa29317048a440018076000297dc5f725f548a62849228a507198494152738cf249ca8d8c0432361422e33e908a8d13197434454d78c96535aa0cc05b266d1bbe28a86ee968350645a040f380aa03ca996c5b126594b7633092dca127181484954e184f25382a6fc60d29bd4fde30193f6a2b700fc8ad4083814e020aa4dc3c92935538e2869158a4ef144c93b54c18ca619ba25cc51b0971525610494c08aef08242bb43c187825252152c2070549433610490cc990f1704643530b81464c2a984c0af261146fe28d91be8f9b19643e647b78cfa1eda3cec02d0f391d0e0358742a823046499b439b873650429e2c3a52851207e331881ea467192c91950ed805e43b2344c329278a1a22a70c21306520bd2a6fc6630b2142162b09085229d53760b4816d1c65536e90393f6a95f0a14a5754d9a4064fdaa6bc1cd24660fb4a02512f8262133a2d7c5af0bc626222d7c5af0bbe2f522d7c5db0cfe1ad45e98bd70bc22dec2d78b3515c208748748bd1142e0ccc87b912f283516be2ed85dd179e191c34a85e116f613c45e186b50b5d535626794d3a17a1a922d7cbd70b5216bc09887e915c153463508582875b0eb426254cf840a073aa66c20b0b4d0aae08d80eb05564d02a65c399015e1b0aa64c0bd0121531e2fb8694a98b00dc08186d0a51f073c94781d0a987171420c531d874e4c72a60c57903a552fe05d9496a97b02d48f354bb8b9e175c20e54b982e23792a5bc0bd07d24cc2a5ac5bf0b9e091a061c20b0185) (ReplayFast.packedGroup 6 0x207c2808527097a5a94585862b17f95a96b5796a52d6b1f7cb2756b3825647f2b53c12b2d4d5ac618b868ead5f09e418b964f0fb2431491e54d1a9a22d0c5b096adacae4402a68cac10cae2d848d596ad16ba5abc9f2910113f217fc3f081e129a15abe5b1914f0fde1a8487b89f8ad5b1aec293881ead574ea49f856a98bbe2d0c8689201a4021f2aa6dc60329b55a9e10787e8ad471f843ef86a10f065a8c58396a5903e149cb268aeead47180486885810cda2bbc1bf84a10a4e4f4ab0ac4bd0ac2340c2528bf8a35746ac27c8d052d465a9421d96150cae1f0439787770fbe5a9c8808b60ad4f04c4a17d42f05f95a9627c8c19169e0c5c81956a3ad46585460a86baac2b2c2cb0a8ac0ad472d3c13c8af8ad431eacb0587ed0b621f02af1c43b16c2177c87f87df0fb21f0495690bb0b6e2d74af184caa77b4ef4a504c1584f22d842ef90ff0fbe1e0c60a953728aa2d0a60ac2790bbe43fc3f086a105760af4ad78b5d0cc6515460a569fa87e03a41448304ad3b1c4c14f51db81de1444096917323b61332b4dc439094a340c3e05699a12e0bf2b4bc66707164f3cb4ad349093d5a3e289968ead27080c0f5569183c256bab47c32704f219f421d81332d12134c2dd85b72196359ab46c2b92a6d5a2e9d487d88c5709e425284390cae0c9c9418d030c555a261938279026655f2b43c65122dd42f63e390bd2329582e33d869b0fda582c3f55685898e14b425e8bff094a14447b951c58c924712af3c4392bcd46a6278909ea1570cbc855909728351bf62ee826125721bf48d4568384c2339aa38c06d28e15866aed945b2a5615eca9a85892c3142a60ea90a88e3306dc95c871905455a0619b9116acff0e6c1f8560d8bee5832a1bc273042606dc17d9437054559f60ea8e87836e0c64743532b865a182c10a932aacf752cc09c51478872129436a9146acf3177430187ef2ce61e544a489d32cef098430c56738bba1944b39567584c253d2b39c7ef0fda59ac8c48783052315bc148866ea26b182c2899134ace30a442b7566f8bc617844bd566d8f821ddc26542e1a8361fb43c187ef0f2a180c32894f70c32185c33682e1299559ae2af86510cf21fbc3f691890f0659a6adf87c0accf43143c85585826619f4955957d0e5e5614269566582e238d2662c345198911ce23987ecacc7173c12456618fbe1d7c22e565f86e20d7a171c4af05c619c2a80d4ff2a02138a9dbc7d920f643149db565da1fe1a342f6831d1291596e90293ce8b0b181c2c2565982b605cc3635615862e5852916d13f22c648b4a965657ac9a1f7ab2ac4a10905594e5508bf92c8b0384ac054478932511c24f55f984e6085417d4c158fbe1f6485d8c15103e1404b268bed2c8a4a8a60ac7df0ed61f843508c152bf259462809288ac9f0c5c346549f877e527ab26c78321a1592e12285f503a512fea6084bf0c31592687992a2ac8f1f7c911564582662d0ab21d53729822fe2954d0c5255157e6ad795f917f154960e7951f2a49590619592b0982b56bc60a507d865641f2b1fc25f268d58f60468244aa871fb43da4359aa860d64275563b97122e7425291c48797175c1e483cb28ae0082b1cc6650c89569e34186650a4e527c06785d10796569ab1bc4c5093158d6223852709d558ce5d28c35218e2a9ab18c4ff213d58be017802d056958b62949288a7cb19949f2562b824e426ab14c38b0cce183c2c8562787161642b12c6390d61588e3339294a26b44d483f562189ee5072b0fc5f9135a5876a0d961ba3324412b0cc21f0bb1585e13f827d0d7a1bc40dc52b38266144c95984ccac2b1a34ade87d8ac2714545f656118ef641fab07c1e10b0958362788694ac171f0489f928cac13182c88b56078fb241eca0d56058c06177c90156038e5e1fb49db532d8b724cb2b00d0bd254557fe289921aabfb191c2bf55fba86e53aaafcc4a50caa45ca930c4a524c157de7208f1902d23edaafac3bb07e957ce87f92230bd62e72af8cb6124462d6a5d1c43b227e458caab84d1245a2e8aaf7c2c90f8157b60ab8d60abd754d42c850a78a0e429a3b9c773254557a635095aea753195c9d455e78caa579698890d0a38b1774af2867505aa0abc8e282b0abcb1f443e591890eba15bc22e81b301ba0ad21d2c3a506f9578e280881eabc31e543c5461f8266187aaefc5f10afd577625591052392462431087d10cd9576e018802f0afd471606e81b308ba47142b755d984be06cc898473d8e7a0ea491855d7816601daaeac7830ce9560621c95809f5335ec7d583d51f514a0621c9280aba70efc1fb55d18cae2b2a956c5612559122e02191ad0916036a9d8c7d92176555c21d87df0ebe1f843a893b125ad573e8799222ab9b1744322468f84f21a3a89ec2832279572e00c801f29360f242a185a08d1f10e434755c9ab92150c2a58faeab933ec42aa9046ab8f140495255c58296360aae1c10708b957060ba8e4e8d1f198434755bf8cda114ca5055bda18a42ec21d81312b2956ee223909f0a9a4f3aadcc04100861662adbc6010c314c3e32b930ea76b195c9da55b587660f629dac271276956ce4d38c232b6307843de55af8c02194c2c153d38cca4f4aad6c5b307b156ae012802908c150d602d9434819b033407455a9878a146c27355a7a67e04e2646cc8d0c3156962f095492209)) (q (ReplayFast.packedGroup 6 0x1074b0a84128c4f195c5038b890762199c3f78b9f07a31a84b4842c9825e48847e7820f05020c14a63950f066a4e3c0fe82c90ba619e432b86852c7a0f4430583b10fda1dac3e092ad0c4e09844d783b52bc6265a313c5ab27290f4633c8da92836319c8f542c98cf2195c313963d059236a430583b10fde1e542f087a907a2185a6d4c08112710b266ca82c90576355c8f08da8ac7b25ec503860b076259bcb1e568b8cae13c451889a30c160ec42f1963d84c24e52939c51324e533f618d909919fa5a2a92dc55f24b6488ab0ac0b700ed4b8616d8271063a4b82a40d4812b720082939d273099954fe1c2835eaa1f0a2409a8304a90317ccaed95252b32013c01052e3988230d455385e505b609c418e80e125c647c208fc11f0339498625e915f24c22ff29dacdb702ae3aca971d2e30fbd4eb6262849aa5670c7c1989000a527578c5474d03944a28fc21c85612bc90ec619996088713199caf5412f825e0ec41c4859d8d6a2c321c4c12f0d6a0ec41c49481087609e432b81310b3a16dc26896152af9167621d82790cfa4aca1c4c12f0d6a0ec460d83b107122ffc25e84a5290209e41d8867d148a0c9468195e6871304bc94983b10be25204a0e84f1071230ec2ce8597148a2a9c16d951c8b3b4eb45d24597a4ea4e6cab89233039a087c1b7908f21b20174b1e4389825e52041d89293283a13c42f8864704f219fc1c48aa705b60c3c070953f29d10e2633385970b3a158c1da8ba505060e249d6c9b504260c4c040832704f2195c17a8dab0e5e551c977834d0f06543a1c4c667273655c40f385cf0711165e2bd945b0b2d4ace3e0872f27594a4e1d8812f25664a4c21d948104f2195c1d8867d025e157c3e0872f0d6a4eb609887b714894cb65ff8ba5087212948e452b38d6a30d2949d293290209e432b83b10cfa04bc35a8c3517fe157c21c95e4a5270ec409792930d6a306a949d481076204bc35a8c35213e13c45d291050f224314522962b0f6d475e1098ba506264414b3382f48c0f4eb488243b18c0e52041d88af90d3b10ec9594607825e5b14a40832928361fac1d8941d0d3a13dc84a832904f2181c4d194eb02562a5c17e820f29ad1a7684a94e08c0f1944b4743b1825e181c9968b050c8e5204b06832f07610ed6223929287632b4c2f08b050c0621ac437941b0fde1fac37f90950007000c4ad89e50376475c53041bba8361fb43c186512ae248cc0e6836f29ee434433682d515de12849cb8525275d000e109831327421a7411c956b05ea0ec41da81a103ee06ec13f8002a65b181ca40812f100e0cbca0d4809877e13c4b06863109c5201e2ee86512cd659cc1378a610c9247a2303d4810c0e0c3c16d832904f2194433e9603265a4ed2303d48106525b14303941b0fda1fac84a89d30f6e049cb26909b151d181e09786472c1a5b2c3038749a46655c493a81cd211e006402e820b2c79181ea40832928361fb43c187ef0f2a1a8413c86510cfa5b244d78809100e158430394c124de59bcaf382df05ba10f42c086190cda185c25680af0e92514ab65c12f0c8e58342f896cb246655c40e6939b28b6007400f85cf0b2218e49cb929f05d6039ab65d48106525b24a0d87eb212a04ac3db8938ad935204344c2130c060c4c34454e186265382b63d6bd153d5b16a40832904f2506cb3587eb147a425410a812b05f95b0e10a860b2d8304ac3f45699865209e427184e90a02049cb4c869ead7f26b4b5ed66b28355aee1098688ac6758cc4da4bed887610e45f656b7803604e2b4ec0e10daa5a72a40c12f0d6a5202b52c6570f421e0cad782bf0cdd52065608b63066a2d8c33c8ac10cae2224443812f2836180c3f787ed0fd61a843ca87832d521194b528b5d0ac25304ad787cd0cda0b7c16e82bb2cd6546c3e08b5b169e10f4a0e84f1164e178430c86172902532ab52d6a5169e10eca0d8513250b1fac89f9284ad531e0c5a1d0d116855a96a0d87ed0ed62b04af191531685578e28a92dca2a7111c2928c15ad2e426a097c12f182a454caf18b0b2d47177c87f87df0f064344a2a8aeeabc704bc1938c14a51b1f7c3ec87c121764a3223ac657094a54dc1608474a2a7454caf186570652310460d964f087609e433e87df0fb21f0485d85b72bd304c4a9655e3abd2578c1938b0b15de1954b51964eac2b0c9452255e9abd20c9c58555e9abc64f942ff860d2c2a279458385df21fe4c8c3f082512bd158561928a3f11a3177c87f87e10fbe1a843c188d0abc70c9c8a9c32f161930565b091532c2a2d3c56086570cee3054af1561595825854b545657a6ce03eab0ad3e513f218345ae94d18bbe43fc8d5d3db21ed454e560812f066a2d8a468d4c1057e56ba067c44709d65adc06748cd82563d9a347c73505f904bea6891ab2d4a454cb5d9615025e2c2c57781dfacae593a097c67d04f204bcaf38bfc825f09e432b83172c9e1a3c98787e10fbe1f6446888cd17f210fc21e86a10f2a1e0c86285df0c0256bc30c86172c8619b417b81dd03be0b7c09786bd29955aee22393e50a4e173427581272d762c2c4f285df236d5aee9328c39148646063db918121ed499613c91010fb243149325153ad4a5aec5858b0d160e454cb2756bbad4a5abc6208c39229e1fac84a96b982561edc52156b7877e13fa9dbc317276e593ab52c67d0d76) (q (ReplayFast.packedGroup 6 0x402a930c5dd23d1345e87b8d172209494632b84a50a224942865c5f321d1402e33396269b5309e433d81332d12340eac3942e81a7034c07d4cfd825e27e42ef90ff0fc21f7c35087832d222d74b5486630c2214ac1c5833f27d21664318864329d207f41578a6a8e3b1c74a9b4c9786d24ef2649d5e30a2a1dacaa14aa18bbe19dc87f925b0fc21f7c8c487832b7d21b630194d88f3b09e4093915f0f6e328c86542c984365252097c2c915422c2c35a8b0d0ca204bc57c86030763144c09696010d3504be164812f15422c2c35a8b0d0ca219e4a878c9709e221b425e8aef094a0ec453080e901c21e74649922704de451a1d8d50f076121b6164812f15422c2c35a8b0d10da21c464b84f10c06502ca01950f00420f2489586510d0a0ec453080e901c21e742fc821d244e42e4a7284d913ca0cdc88b92bf0fda2c14b0c9655278d1e76569895b27960c640408d3e8763502c35a8b0d0c924884140938f13ca256c182833704c24c7c1d881cb0f39325e09782c915422c2ca05886d10e2500ca8780210d6a2c34328941d29fe2c142808603100e1a6a5f6d287174704b4b244aa195420b24b514aa185922c343288aa12bfe2be2550c651059204bc5508a61063a038434687df0fb21f8c3af907b0dca5604577915321362c1c0939659229d2a8691089e512b6182c2f6831f066e480a426caa12d22274a164c12f05921ad432b884d244e48841378ba317da3064552867b2d3e13e40708c97228e51545fe4bed859204bc42692270c724a242808ba3025e0b244269227051242e409d807b0d562e8c097884d244e42e409386412442445488e95f30fbe1f643c190bb254636a25d1c12f109a489c31c962d05912136097940b05921ad432b884d2d3e340c27c92610cee59743ef87d917462fb467e900b024e0c1c18285cf04de18e4358850125194ade28086b0a01712f485d87830cee0b2432b92a32a5a14042db881f256e1b540f69643151e0aec252900a99fb19dc54b8cfd134549864d98aa52403038418c8eac9a0704bc1648d03060a47ae31c962c9a070b2435a8ba31a062134164965d0fc21f7c38587831a0a590c16d89d312922a8474cc3312b613416294881e97475154164484d825e502c16486b50cae0a0418281271a0a3a64426836f263e072c3ce923b05aa19bc3e58ba324023062682c12f05020c140938fcf0446175c2e985c728160b2435a8e9909f22134b17836f263e072c3ce923b05aa47ac68286632c861f2c9008c392a3a290a900d163245a4a1c4d14d058d0a489499f8d04a3d7174c3428665267e4cba74cc12f1f9e173c140830505921ad49f28e991a07340c5214e99859204bc7e785cf27ca0a04182940b1d32207c358862d06de4c7c0e5879d24760b542ef92012c853a6629482c89b5353a454b4d0588a2004c1b8835b1ea20fc41d595209a070b2435a833124c124e66828f192bde401a426c12f1f9e173c16486b50c5a1ac428089391a0636a442689b29b5310ec30285e304c232342664d038c0a30644d18a0784c24c8a49cca4314622136b249100859304bc34286bb28160b24484890b109a2a9c16d89390bf208749138289148a54749908c3a92730b244268aa7025e26d4b4f80e106323a9c1988a44909b0b2409786bb281619249108281148a26d41828261263e0dbc0e5879d06620ec23cec0cb28221e74073834d0f5b016c13643b1a4760d1c3d6901302a63a621b7c281056a032c9c742c9859204bc35d940b0cae1a141d885f91036087491390b928ae539413786390c860a2434a8939140e13dcaa5940309b213740d983350c06445c3f687170ed6340c4269293004258641af836f1b51281e2fc8695024e0874b0692990366281c32b87ed0fd61c5c6338a971a070b6c07082a0927317e409794e5244e09bc85c821d281624e4aa582a503a60814924834c9273049c32b960d140e1facb358c671825202e043813a876304bc35d82c90cf2502c32b83b10c8e17c4a0e951f2a2e180c4058307060a173c2eb822304de18e43218289127213dca2d84eb0b221404a92869b00c21fbc3f680f5098a1a843af849b1a065a44b294939abb65664a40480b825e1aec164969f076217c4323940b2a2e5074a8f86790cae24e413786390c86202c27b84d9066a506c3f6876b1b5212f4949969b01c23a9c18c89969b53516cb4a93ae98cf44fc21d84d10b6e546a49cc12f0d760b241d8941d0be2191ca0595172a3e0c0c2e585d7101613dca2d84d926065232405c12f2d3e0ec4323960d140e24e440589a2927310ec49c4a07866a506a49cc127140d202e54b8a31063203841998ea6876304bcb4f83b113a624e49c38a3c8763195c19983b12cf22a7c40589ac94ef038416d8319053d28fe53b93871739202e07083191d4d0b2619a86bb025e428c91082810c920c142e582c92d1610ec093865710160ec4503c7eb227e26be28984cc90170a0418281272c5e19e432b882f0c06506c85e87ef0fda1fac51286a10f0644fc8d784d10cce16dc51f87c12b5e189e15d94c0859304bc910940b05020c1498f8fcf0446175c2e985c7041e58bc33c86570d0a13dca8784db09b24e3c32281b30592189421c8627140e182c1d887ef0dfe1e542f087a9173e202c4cb8021070a26ba5cfc5e104c255d411a4a078d0a2894333952b135f) (ReplayFast.packedGroup 6 0x9d69df8c9329b62d2a0ddc0ef094a10e432b85010a8e4b7465187690e8e1efc3e4968c825f2d2c8e18b2482530dc41f840039616165c35a8b0d0ca2180c00183b115f1000e58585970b3a2c2c2cb886b10de04bc191860328361fbc3f687eb100e1bfc3c19095160a191cb068ad30bc24344577812900062b02094c597025e279458583232836201c58286472c1a2b4c2f085f10fd61b8c3f687830e2e1fbc37f875106861944435886f0376298407082e3278e2e744ad821d226242dc0d9807f289e0f6c2298363051e0a8c0af82e104ea09dc09486bc87b72b4c2f083dd083e0f6c1d791150c1e1494a958414851f04bc191941b0fda194433c859729ee0a3c9569153160d2e7618c83b584220984ab541bb8b2e04bc4f28b0b0646506c4038b050c8e583456985e10ac61fbc3ca86ff0c060cfc33f828103760abc1da895b03662c1c1088b9f21092d6e18b964f02564692585c597161604bc19186bb0672279456085df23f52d3e16d92c8953f13fc2714889825a555a303c55f0c0d221e21d8657094a476a426c7830abe59a22cbc8871112165c426812f067229143428343153e30d42f8941d09ee2d3c4da821d2b0e2a9c16d951d21d230ea5a7c5971112221c426812f06722a7c61a941d09ee17c4a7c8c1b025a29143428323168630ec874860f0602402cb424b4383c2424a54fc12f110e0ce442688890cae2d6c444884d025e221c19c8597183604b4aa08ba50bee0cfc21d8a451212242c34282810c92471415784a503662ffc7de8c3b2c460c048744a3d84be542c1234889825e2224443c597109a195c0978323110e1ad409783230cae165c5a7843b1b5204bc1918657109a165c4438cfd16c1221e5b18c1b0cfa09e421d81310f3b55f46814597909a195c09788870f3a191c51e83392c1a0cfc2cb84bd17fe12940778a9f154e0b6c13880e119e233b48a34a9f974a0a048b291d52a1a023c4da80811ab1165e426812f147a0ce43ce88870c8e583452285f10646165c55382db2a3a454c61d45978d060a04af78596947b28f43ce4a77ad2a4f4a2cbcc3b0b2e078484989b4947f06cc4bdc0dd05591e76097879d11130ce435d479d825e2224443865706461ab43578a770cfa28fc25e897b2d5e1e745fe4a3f84f204bc19180cf024e499452187b70e621cbc35087172d2230e451f9481154929de5b089f922021f843ef86a10e2e1e0cb488b5d25c229ac5a18a3f819e192c9ca95a70be613fa4bdc97b14852226426812f06462d8cb578c40910f1a0c426812f1112221c2fc85f7147e0ce461a8ba52c66291468b8649050229da51fc889110e17dc2fc86b5147d1e760958439094a03bc3ce93ae947f2134097832316c630d44da827923ad221e444884d025e221c19c8a45186a3104911860526461f841309189136a44142fd8ba49113213432b812f111228fc19c8c35153e2d6e55382db06720d0c9c481b3036e44c44da4a9f909a04bc19c8a450d061924140960d174a345c53bd32d2bde30ea51fc889147b04bc4e9c6b506751e763ce8cb2911321340978889110e0ce49714887825e0c8c44382db04e203844e98b61061e55d24e9c0e104e20b6c18e829f0e2e1f7c880497b93f25ac45124889825e213414688870672291461a8c410c0a488c99187e104be09848c489b52a0e08749b948878cae274c3e5888718662d84521855f025619f413c87b70e621cbc8c49668910f274c3e5812f064625ec3f091892d5e195c443888916b627e4a50860515424c8c336950706ce09ec131826104ca28c6257912893a742548b1897b2d722d824bdd64f2be121364268c19025e195c191897b067e506c3f6878313a6180ca7483b1152d274e09783232836195c14091d50c06274c1d889a293a7180c3f787950cae0ec42f19677146125ee4e9884d025e0c8c4bd8c2e93a7421c60c884d025e195c191864905020cfca0d82af0fde06cc8c486032aa60ec4609497b8cae09c454b89d30c160ec2426d087183204bc191884d0bf217c42fb8a3d12f6587ca0d87ed0e2e28fc1389679153d28fe097832314ee5b1a4bdca3f12f528f62e3864905020c241b781b30c9217dc2f885db0cae04bc191941b0fde462437f8b9d2c3e4b640408a3d0422098411a4b9da4c22e72426d087183204bc33f832317ee191cb06833f28361fbc3f686a10ed61e0c77e94e9109a454c9494efd825e0c8ca0d87ef0dfe1fb432b8281055e48ec8ea81b3019259349e384a11dfa57bca958525092d3bf65128b89132e59bc1088261010208d25fbc12f06463bf45fb8c2fad8e421c60c80e105b604bc191941b0fda1c5c150829f03660c64b5f834322612fde77e9087183204bc33f83230c920a0419f941b24761fbc3f680dd0d421d7cac08bf72bde59ac51e9691185d2fdeb358bf69dfb3064097832304e23bf454f941b2cf2087495f4efd84de421c60c812f0cfe195c19186492c1a0cfca0d923b055e1fb406e80c903fa1d7c3c195812b1657bc2cf866f05760af477e55ef8aca0ed2ac5c26f0c522fdcac5963aab0f073491983ed048955d6afd829eaa871faca4ad1632445306634b833b025d2d3e5a78c1909f204f418b812b1ebd520616d942f81c20c3c14f53af842a09e432b84390f821cbc3db82f5029a451a9cac6830aca0ed4a59828502714a36093860f26be))))) (q (q (q (ReplayFast.packedGroup 6 0x157c9ce94a10bf20f3cabf92be90bb29cc42e8a8484ef0ca432b8279061e09dcb0147ab8d72000c25587ab0fe21b24286908891e7499c3f848f1884614fc0aa83d891cb0ca413c88e52d7a53a44a148e5a9d6252a3cec67d08761e7246fc2fd0b6a16eca6a47e78bce15ba3d5c50d0f551dd63ba90970fcd236e28a8bf290d716cc269485d88464e72312c62509a120e60408c6e900f09e4a40471d861e275a36bc05d28fd16660e5899e85c7186430b94cb0cd90a3e2b086d721ed044634b800302220a3c171832929b60ca4a0d87ed0f0643445f942e385c60ca4a6d832928361fb43c194e915350b8e19482790cae5af4a0d87ed0fd61e0c84a82e311e223cc60f94e11352073491985f529ee19b416a84a123aa4e5c156864305060a14064849b0932516c1aa85430a9244dca57808707ed0a3e001869702220a3c19481cb05c6506c3f59095025612fe3db8a2c851f0ca414782e328361fac84a812b29d61edc4eb428fa77e0ca413c869705c65af4a0d87ef0fda1e543c1833b213e155414784bf2ae2002c00995732b9512fe194941b0fd64254855812b0f6e24f2147cba7051e0b82171c65705c511dea5791d485c709e419493b6857b182ca4941cb866a324a097c51f25210446097811103962d645ba8b4d0bbe43fc3ef876b24a1072e32b8603039610ecaff8b4b094a143c8ca87ed0ed61e0c8b99537057a582a0e5cb5703770cd4a6d4111800606ec19a8b750bbe43fc3ef96a516de199c2ef90ff0fbe1e0c32b851f071653a4336866f14e2128416a93cf0896120c24b8631022106ee09791a703762d645ba85df21fe1f6485d81cb11122cba0e5c0030bbe43fc3ec90bb2b8e1f7c3c187e10d4210ec32b812d2a5a0ebc2db842f242e1b543378b6f057656ba0ddc6570c06536c1d88b56825317cc89b8129004104be001812f039612fc19a82e30646543ca01940b0cae177c0dd88e521fe1f7c3af87170ed64b8454a885b10ba10e425280ef0042116c23b844d07920d849bb41bb8bbe19dc191925d2a1e500ca0584ed0b3243fc3ef871725c22a5442d885d004206eca7f459989da177c191950f24423f3c2e385cf21fe563c3f087df00620d848c4876b0f065a94a5088db21f645b40208043123618dc2cc44bf83960cd425f82e3866229620e5c0030396201c4358c1101de129438e8ab705020b8c52c8bb510720cfc92e8f190a9a3c5a41cc4a508724724625864b0bc20ac48ea82af01ba271c0d995810102098410887610dfe08d238ec65705b609c438e42e3925a24a4276907705c6312c2ee883890d7177c43590ff0fbe1c5c3c188df11cb177c87f87e123121f7c3c189390dfe434447288e9172628bc602864b0a3644e41b781cd076a268249cd10521a22e4a435c5df10d643fc3ef87170f06237e97090d1152921ae27685df0cee195c14090ff0fbe1d7c3b5878310d6236c9fd916d026a457c3188437271e58bc0fe8939067e0ac406e93372b0201341718c0491b713b41df85010a9221bc2f992f921a223a4171486fa5ba3012435c5df21fe1f7c3c187e10e16462433b86572b7e496c2b790d10cde06cc51782bb0c0a1ef499189a104be087486b4839a1a21f443e491890e8e15bc96e81b30a020dbc318916c900f000c0e584bf100e2adc16d8a592a3a454c6284807a77e072c341828114b2201c625864b2bde1d246288b43138d201e9df8bb50a32345cadd8c50897f177c00193bf21fe1f7c38b92e10fc21a8428c84bf13b25a443e1d15315611dfe10e93cc897f177c87f87df0f061f8435086ff23121d3422384650d06131c32b828106c612fc32595ef0e92023c2ce877f2d2227041dac31f07691dfe2ef90ff0fbe1e0c3f087950cae20ec529883f127e1804a60831f01020b7c16e866d2646185c6d985170efe532a2ceca112d222eba25fc6a1149a5a441edd15318890d8e2b7866f0cda06cc16a84a1272e0ab4064849883970d8c0e594db28361fb43c187ef0d4246246498b91220a300c1ed94e915250f6e47088dd0502192c8b28a2d2d2230241ed85430aa244e409a836f09ba0714307950287b70a048b2864b11c2237483b813506de0714010851b29fd0d8e0e594db09da324ca0d87ed0f0653a447088db11ba237ca0d87ef2312195c5498a2d05c6300cb5e939d29ea1774a5094f70ade0d9c13d80af04c2098c3e182df26090b8e1409077026e04d42f9864b27220dba0e5d41b0fda072c13bc78329d1072ea6d93bf0a32506c3f786a1231209dc88281cb2b762abcb4889d6839717849df85190fde1a8437f86830502072cb4882e10c9657bcb178749137e02041308211046a245c89c81b306dd0b868a98c4283970a042f093bf0a321fb43c187ef0f2a1a8441c8a4b106a192c89c95bb213e12e41b78a510e9215540e5828f298256bca63893d0b4a0cfc1628081056203246af4277a8361fbc3508a0f2d22454c5d6412f800604bc19a8b750bbe43fc3ef87832d4a2dbc17082758a3256ea097c275025e2dd459791c30fc246248828b690fbe1c5c9708a710f061e5413b82e1a1a22d3213bc33b0a32177c13b85552b762dbc147c601097d09dea4d90332ae20c7c4ba412f84ea506c3f5916329b62cb43f6876b2bc604bc19d85e128361fb43c187ef0f2a180c84f8555097e454c5b64275a77e09d45ba96ad1699) (ReplayFast.packedGroup 6 0x48e0ef8439042e044409185970956328c54a865708aa16d49e38b9308461e242dcc1970a7d16d635d855d89e211d62fb83ea83bf16d409185970956085c25e81110cae16ac2d88d190d761a4c67c847503be2fdc3d993a30626260c2ae8ca314f915764eb958d2465077e09185970956085c25e8d1908ea13dc35d8cf90d2631542ae85610b72157c0ef81110cae09e433e8ba9188a108c68a83c50c1e17645269329064a31ac67e969b02aa331223ac217024612f42cb84ab0d76346467c86910d2616dc0ef81110cae13c423a8bf72bb61ddc36588fb19460c4c54e8477135511d609185970956085c25e86bb1a3213c42db855f03be044423a8c21227e1b2a2dac1df04f219f4af344758956195c3e5867105b61da408882790cfa2abc324960d150a308428184750f39077e09185970956085c25e81110cae09e46518a950d7619f42558a85180a17c45fb83eb0e9e1e240ef8bf509e22e4c2f0845f0b6e23c467c445f8f7e2be20efc131174d048e10b8111024610e435c8ced1821048e6768122838b0c5c5fe41238246077c10b81110b6a12940e2845f0ac213bc6288bb50aa215342a18d15078a183c2498413289e516c63583d51a15117e2b0855f03be0444177949b1a321ae42a38557176a312c6288ca3156e55c43078493138e1d0c41c41c58cfa09e408882172bce16d2091c123062e0c9c987412383be13b410b81110cae181c25286bd0abe346435c85470aae24a44968c4b22da4fec65185f30c62190c2278ab72a5e04a47a881c50246117a35ec6070cae09e433e95e48c0f085c08885b58d7230422cec32705f9077e2ce8111042e30e40ef8bf48b3b044410b84550cae1ae45858c2c88ab10ec21c8bf4887f30cc911421799da085c47b85270cca111c21f860d27d110fe21f821711ee149c33284470cae11542cb80cf024e167430091070fa21a842c0837f14ed167632b8a5119661eda22ac6b7042d10fe35a8216887b17c4aed43db8d6e000a171c4f1293d0b760958bfd288241d210bc3db0d7623dc8a982170b3a23dc9df83db0222195c171962b05ba1cac5fe42dd82220b8c2f0843f087a0c9c40382dc887f09e419391fc887b31444e382790cfa084c04082fb0e5e1ccc93786e508aa057a171c313061e0c5c4e382dd8e922ada10bc59d0bc20f6c088865705ba325c257821685bb09e4625831704330c9cb5942178bc2044432b82790cfa2a8488286071256249c3c8873f231210fc21e8327025643143d987d105fa19bc2da8219042e0b7435e82e28b3b23dc9df83db022233b45da43db91ee044432b86b90b2e12ac65191a90b3a17842118b9f07b61f0c211873c9a07017c918473da136454c3a489c1298e0c4c040873c87b7195c21185e1173e12ac64b88f702220f6a2cec8f70d72165c8d48111095623dc32b866d0fa2454c350859c8e7b36b439e8dae91634ef433683610fa622c41f84cf1862e47f25cfc601173d23de61c82ef19e2165c47b84f9027a33b451c8325032e04ac7a183451ed123de35a88f6900f57ec4034cfd8e5e1e2417e82f5029214fa678c6b711ef30e408888f7185a33b618b964f0fb243145fec279064e48f247bc1111872195c35c8597095623dc27b8b9b283a325c61048f7822230e42cb84ab19462a7447d88f70bee2ff461086470d2a11dc4d58a3b0626195c5838cb397ee1cba651c65705b6201c9dc867097fb165c255865704f219f42ee93bd150a19b41b084570f961e0c37183bb064e065c0958bfd258e0562637c6010c2d310e19289d8974f10ec5fb877709a216dc5d34c398cae10ec5854c33a3ca441a617d1ab2445306632b969123de441a609d36701e92ff63d987890e5e14e430b853f0b6a059c17e4bf78f06441a5d3d51b15f12e7e9f1910696170c9c6d44b0784f2463a57cc7cb220d2abe5558a858abe4c443364a61842a0bd24ebc1cd24664e6c3a494f128b6173c337859105aa4e5a4dfcbc3094e2eda49ec0ef177d24e613084230bc2186a46fc6030c2d09de2f08980822304442978277210d22c6364841f0a7122be19494da86a34e7c9c6411186520d44194827705de0444a6d82772d86287a456c74505d91eae5f190f7143d1cb61e2851b09d50d8e0e094f086a3506c3f590950cae09e4098851311bd09de35c87ab04ee0ca432b827902621cb415e8a1684ef0ca4a0d87eb212a1eac35c8363115e22b44588bc3116653844c382770c924d1427b83cd06a211dc5e243518652506c3f791890fda195c13c867d0abe53d4a7b939d29421f0405782df05ba109c1a8873884ef09dc540472d8262141439688de88ef535c0e69587043e501c1a3847691cb09e433e88e48f3b04c43ce48e58a0a10ecb50485d832e45a2344cfb702aa36da1b1c6b90652195c3d5941b0fda1fac3c1909506c617dcb0684f1077e18c432486472d32083c10988e5257e09dc54243638652506c3f590950c060d8c2f886890be20ca4a0d87f10d92180c13b893d10ba5a9c9cd485d94e6108c4df4689865204aca7586890fd22a0c4c4820f27350d8e194941b0fda1e0c3f791890cae19f4344893904ee21744a584a713ae108c5bb8b7d088e14942ee836293af4e0ca0d49bf8a1a42c24a5d3c9283524f6194941b0fd64254a7087ef0f2a180c9d289769273506c3f791890c062f3c5bd85af1312)) (q (ReplayFast.packedGroup 6 0x244c36f84ab0a5e23dc170864b0c622fbc5618b5122a60f1425e8b4509d6142c077915f1e512fbe0918afb22a65ab4578491389560b84489850722f1244e17091010956141c3ec90bb0fbe1d7c21d886f88ba051495146df89561b7c3c2886f0a02422236fc6df0a0221be1da93df11ed1b7e85d82e1076a192c319862d06720c14093910125461f7cb26962d28aa2fba1dac8f705c2192c1da80030956065c489853b0f0e1e1436f886f1841244e318862d0a02142c60288878c1e4fa2437c747162a454c43743b58c962c5447b82e10c6244043ef876b076a04bc602886f24a214048b68c20876b192c17088f722021f8437f8a4d076a183c44343b597520ed44de48878c66192c59c82e11226049c5d48c33184245942f588f722021f843ca8a4d0c5a221c20f8c930c0a186c12f93270489221e319864b16720b844898127175230cc610916511ee221c3168c4b067e324c12282ad28320232649c1fd038e5452625d4bd0a36124a623c30121fa552c0e0913a9227192c59c88f705c218cc93c8309137a173c9438b3926be2c5448989110fbe1dac6238c212272140428c886e988f1f7c3b58b1524a2402c6024c33aaae43cc8e1488791ee0b8432586330c5a311c5b48fcf060a173ca05888718663082623c64b05de2ce2443cb150b22221c1c58c04986748844de8fcf0446502c52689112a1e2c54af58331063e3014601d15f2781282601d80390b0923de47b8a0905c2192c6018337183f177c8a54c03961e2f7619b94da91ef23dc50482e10c96311452581e116292dbe128932296bb43fc2839648948f458cb2748f787b623dc09184ab05c2192c5a98b0e91ef12ac170819716a623dc31683391f9e173c88086b10fc6140496f4a3386723f3c2e786b0944f47948e14a098c962d740018a090d6e2932504c64b0c620b845ae8003148e2dbc504851314652826318864b05c22dbc280862d22da28248e187e10d422d4c25084a5144e12541bf87cc96df194490d86c714661fac8b191c314122dae28d916c96cf065c4eb4b5d8c96291c17084ab16a7194c2ef93ec9497177cad793db21fd0b86325864916ba312c3168bdd188e2d4c52586b105c214ac6018b6b16ce43425b5c0ef16252d9e3e48747250214ac6014a4b8c9619245ae8c4b17ba311c5a982e10b9e1aac3068fcf0b3e292c5b3832b20b10b86325864916ba312c6238bdd05c2000c3168507183e58b45a9c33916a52d763258649188e2f7417080031496182c594c1970a1a4ffa170c64b0c92311c5948c4b17ba2d7460f8a4b16260cd4a0d8c930fde300c350969105c12d763288513025a4a8c3bd87f1256a292a3e3c50f29a61f1a594c6490c961a5c5944b539626048c5b34b478ca24c64b434b39962a048c5b44b298d6e312a585d07b25692be6b39968687070e0c5ae818915f10e0e0cb8382958b5a1c528c42321810e0e59c838309562daa1c1c8f716de0e0c29d878520f6345247bc18914a10e0e0c48b6d1866143428a851316ba2d1c47b8b5283132ce45858b5d03122dbc286838316d6275e255865124210e0e585819716b906265858b5d032e2c2c5ae8b390bbe43fc3f186c90fb21ba45b584ab158a2ca467c853f0a762d1c20f85010a0e19945a983c521361844a2a8447024e275c20983230126479c1c1818900b603b4b1b4c6b8a0e4a925d3c61108252c2e5d38b4716162ce25d3cac516524efc5a98b39174e144c8468b6a958b2ce48e187d921762b145a9907f0a26141c6358b6e958b33f45d391c30fb241ec5b5941b066a2b1268bc07323a134568ac8ac493ab180c4ea4d0b873e0e3267ecb3923861f8c3648b5d19fa2d1c2858423216533f634383cd2c6133e628592da998b01cc09c4cb3a48219b2651d10d2961325e0968f4498d71adc5ae4c558c0647ca61cc5090cb645ba619c6b516dd2e9e35b8b6e96175ab45b54af98d722db23dfc2710f7d2abe27c83f094ef1944282937894a31ad45b649d7883e4682496c3bf2c6923ee0d581e691ef111c8df41418c8a4cfc26d814091e3482ca6048cd8232439241cc14d1e95201e04794c704460c223e1c1971af51ee61c386688f3b56b430b4775aa0e1da68c292228e931e54398473d865e1dd2395c1512ac11ca62f9959881e7013407946bd8d0657ba2c2c6590b0918ae2f492b8854b06a4152435d8d0a0d7225fc0270e510ba617484be8c0f178421186070ade08ac118861d0f7256d2303c5e108461e6439f87530f6656d4117861c8b6b01742d345ab861e0c4c4a84597a33e3f4217ec32305f912fe10482ac88bf14748b6412399da048a22dc529247111560d581ec842f45040f541238b6a165c2558217097a115421c843b086e048c35a8bf308b6117c35784d9064e233222fc4550872085c21d81230d6a2fcc2da84370b2e12f4255845b09fe0efc275812708aa10e410b85b50b2e12ac32b866d0f96425425f445b878a138c357832720a1115610b865704f211542da8597097a12ac22d831719f1116e33e87c12d69115622f85b10b5615842af8123042e195c2da8597097a12ac68c86b509f213fc22a83bf0956300c60485f30c1a441c3e887cb0f2a1d7430b845b083e0d84294849326ca0fd222fc65704f216d42cb867d08bd16d635b812288ab048c33e84550a021abc31544558a16346a0efc50b2505) (q (ReplayFast.packedGroup 6 0x16a48ac87eb22c60444170864924462cf22d4c2e10b521fac8b192231e9619245744f4b8b521fb41da87831a2b194488345a9876a194434d869f0b520cbc1da8d1515762fdc3ef90fe9a2b19245644b6f8a1a4aba5b5d11122cd2d7684d8c0e953f0cac17c4a4fa02e38dc12990028f9b27ac19489fa8e770da42f292d727621a2c0a781572aae444c34c469d8a0e3d1234cc43b06d2118230fd2a1270a1e4208bc6310c5a045c24a43b5876a187c30186992a120b843248be72a86445a34cc3b50c3e2b9c1998a1c8c3f1a6430f83b5146e1a741998afe8d3b187c34c8b6b0d3a2bfa34cc3b516ba145452783b50c060b845b58b5d0a0218c434c92230fc21e54350918922da0f342f28bfb22a630dc991856d0c2e1f3405794870e764cea527c3b50a1a2d7234ccb5d0a0219243188699078a2a7a1eec42507ba029c30d4699876a2dbc1708b6b0bca09d491187e123121a648a5910517551a665b58b6f04ea2d741da869905c2488c3ec907b0c0634545279155162d345691187e10d4246248dd9323220a09445064b6f96d60ed45b781bb15e52dbe1da851516b92dae5ae861f076a19246148b6b187a1924280863122da2ec4170961b0a0245b45d88b6f0a2a30325b7c60304ea4414ad28c4d0f2219648a787672376094452a4b6b8a1a0ed25aec3b50d2e192435d86490c3e2d7461483b50c060b84aa1861f076a1a6c32e8afe96bb0ed430182e10c9218c45ae87ef0fd646248b1851b22da488c8828bb096bb1a6c32e865b16ba09d45794b5d8d8e2c5a4a6c6490d7523962ee8369076641fc21190f48c3f0ed430f8649210d1a8e32e88e48c3f0ed430f86a315ce2f7450e46a385c2187c2f283b50d46180c4f592230fc21f64350907b232a34545798ad7025e2c5c32c914b16de46ea351c3b5066a187c34ed4db0769187e32483b50c3e18bc3168be7163a2dc421d86030cba2954199869d1762144c86787ef0fda1c2c350876b21ee3134307812f228630344e180ef0f7a47fc23d469d94aa44d45f3461f8c3e1a7457392770d45187e5f38b1d0cba5a3a1ebc60322cd0ed65ae861f16d60b84319862d07ae3d2c5e9843b24461f6485d90c5076a4a2428084cd024e04cc1828b5e876b0ce45af8a41076a2c2222fc26129450f5e5ae8b6b1ea218c45b583d716ba18b422f962d0a520c8c19c894d16bd2d7630f8b6b05c218cc3168b5d20b258b49449455179214045de844124461f6485d84cd024e04cc1828b3aa0b30b842f28339167628745738cf1842a324a5aec61f19e22d741704cf18c3e0b8491187e30d922dac3168cf12c5a51545f88efd832e33e2678cb6b05c2157c19c8cf10a0214a42958b5515fe2fc421c84a3183933c65b583390646187c17092230fc61b243f086a1129a2d544fd8ac721ee0e0c0cb915319f22d224a6c2e10c3e0f5c1dd85e50c62253451b89eb09d609e40938cf0929b0b8430f85e523f5187e1eb8b6b0c9218b430f8c29129a58b260ec67d04f203bc3309254929b1924318861f1852117c61e83bf17ce0ce45b88a55163a14a42758127032e1edc39887330d421b2487b8cf9189a454c606461f8c9229543248be70c5a1adc61e85070876253494483390c3d25363248be70d6e30f421d852b181a128c853461f96e2253458e43d78c92307452a8c1d16d60b843248bb117ce18b477e8c290766187c2919455187a303421183d68c3f0c8c19c861f16e130765b586310c5a30745c09059179258b41e2852909d6049c8e187d9218a287419c8b3b0f6e2b9a82cc3b316d6470c3ec90bb1abe2ef47a5945517a60ce424e8b3a9e971adc5b54d5f8a2245ea60ecb6b183a357c7a58f518d6e305a7a5cb6b1dfb1adc6d44d5f983a0b842f28b6b21fe1f848c48d591abd36a6324845b8c62116a6afd105172d356632486310a5e116e27f845a983b2dac17095cf254a0b8491185071a2a1adc5d04b6b8c922fa46298b6b185630745d98c33825a30ca60ecc1d16e6295c1708be90c92314c5b58c2b16ba30fc3178b1f025a48b43cf90f7189e0eec097860f181e44742888bed13892d762ee812d16b92dae3248c5317d20b8491187e10fc61a843648b6b187e065c67c8c0f14ae2c7c87b9153189d2dae3188b6b17d20b845d9864918a6346e8e18d15ab461f8267ec33f055930763248c53062e0b843248c530bba1a2c3ec90c516cb2ff458f4aaf8c2e0d8420f8aae870f0e1c2c843b582661eda170c64b076a0b845884a498a52244a170c3b50c9629241da864b183a2d9410a832516b60b8260ec64b076a18b467e8c1d1a2a312468cc3392c5934561da864b14920cc4a6d82e099fb0ed43258a4917b60b84319862d19fa48847e783051372173c0939287245a1f643f590bb22aa4a8c95b8c4899fb0ce4624865d2bfd0ed617083b50c9633f45ef8ae317ba286267ec3b50c962b8c50c8cfd06721adc5e7833128aa2eec25e925d24bd33f61da864b14322cdc10a8ae305c2177c649c31729f91b7e85d90c521150ed636f87d920f60ed4a0d864b19260ed419a89e699271b7c3ec907b076a312e3288b458c165a02523c6312cb5244e1e284ea8dbf440417043b5876a1b7c1ed48f7874208242d346df85c223dc280864b076a1b7c4898b45095642245238786968b14042558b510a4e2d14b26878921112fbe1df84ea91ef) (ReplayFast.packedGroup 6 0x46242b683672a0e1f7c3c187950d42346c33b8069076a0a3408b8baf0ca618048dd94c10cda213430c8617057607c425780af097d10fe329843e874b192c1cd83a51279282e09582fa92f7031c00185e521fe1f843ef91890ebe1e0ca8391070cea06cc31082d512f611723b4c5e50ed215b24d4c0c7214d260603f9360914b048c58148a1865647ea290cc472441116e1c1812316350f6e5ba812316410bf61a382ac822f01a413d8b85076a045c597812315b509ee1da827b07b609ec35b8b7a84f709ec08b82e10c62116c59185211ab22de491181330fb242ec86284cd093a2af431485bb05f9148628085070a162de460a8b7688b71484283850b022e0ed422d8481170d148613d83b5095626a4170445b88b6048c8a98ace88b7454c592427b822e0ed43248b83165a048c56c41178c92045c13d8b99170601a45da82e10c660ce450783052442207c2ee8605024e260428092a304c2323213dc649022e01a45da845b0d6e2ed208bc069022e28445c283b505c22b6c13d84f58c0a281a13dc65711422294146860526462a84911826504c609ec3f087df23121e0ca5095070cda0d9c518411785c2291c08b8339103e14045d19222890318c4316852b110d045e19c8a47022e0ed4170864b0c92207c91187df2c9a282c5c38521018e13d482891f9090247da505ca0b103d291e30683b505c22d9c5bc8339103e291c3ed922296cf0b843198339103e140491187d921762af40938304822f01a41da82e10646045c5c2860d103e488c3ec87e321761b242808a4716f204b455ec4cd088251545bb4a478a024f9428e8b7716f61b060cb9212822f0c8c1da82e10c661b0408b881f0a02488c3ef87d92c9a42ec5238127254651545c34a4786460c1208bc069022d1b063608069076a0b8408b8a0b8a02147400180c7135349a491146c1864601a440f811794220cc456d4069876a1b0417085e500d214044d48631022e1434001916d0a2a194491187d920f62d145238a03182a282c8a589dd866a2772523c6c105c2346c08b4a35895e037c2314a23866e0cbc4fe46c1822e0b8436083b52c3a192419b833513d91b060348501135218c41da81170a1a000c8b685150c922e4460a8bad0d820cd456c49e9982a2af24a5c65112951b060348501076a1944318862d0d8126a6034851300d2140432486310c5a26a45808a390a2a45545f987ef110e1a8487b8c2493530ed432882e113d226a44f149e985c2179403485010c6218b428a833513d2288c443914b146923ce1e68081100e13f46d845a9a0f645522ccc7eb22a9045e034850d076a01a43288117148e16644798bc315be45543f787ed0d421e0c87b82f90b5127a64f482e0948f045c03485131429045e034811715c2285c8aa85150fde2ee4350915308f343dc5e84117876a045c034865105c2145423c89a9142527a6aa191549353550c5a24479876a045c17085e500d2140432886310e5a5a5c91187d920f62d144ef8a1b066a452a08bc0690a020ed432488bf11822f5450f8ae902220ccc59e88f3179644e409a8515177e09d423c811691e7144c0344837966a044457046c1a602453c1bf87ed092a1e0c90245a98a262f1a2ccc5130a2a2eda23ccbe306fe4c020ccc19902b50bce0fc9506834342ec90740c78956000a034c3b52d0e16a4179843b13d20ed423c86510cf20b842af8649051a1fbc3f687eb23121e543af87c1227e56ac951907f099601a406385ad0b660edc8018b470c2e18642b784ad015e10ac0fd81a10eae1bd436081b904c220da179c9e905e60ed423c85a900060b8432488f30b325a1c1da48f396ae5a1c80187ef094a46245a59105277e2cb22ccc9e9076a11e42d4800305c219244d487ef13d20ed423c85a900060b84324961b0c161e548c485dd168e1864130856f05aa097c2cc81b3055a091493c821d11e526a63f687830fde462451c910521a2283c9df8a2c8b3326a44c08963277e16624f4c2e113d2550c36349e9876a0b842f28651253a0b84b2382e12a861e0c2d483b50ca211e4001869b0c1627a4b26833505f227824f4c33513d10e161c28412927b18c4316939285f3147c52342f385e60ed432882e1065e0be494d919685f30be41da81110c9227b217cc2f3076a19443058215065a1a943f5909502560be2387c31312c50bce1da85a905e612bc80142f385c20ed419794f5076a16a414682e1065e044432896870bba180cb5e94f7273a1fbc17981fb21c602bca888d330e4e1c3c13345a985c20ed432890590c920ed42d48b3d02222ba22d4d0850c920ed43288a1f256a1fbc19b87952312182c2d49279043a0ed432882e10bba1864a7b856f04be0b540d98245055a23cea0c935a8b530ed43288649143e4ad43f787950c160b844c885e92ced11e63168649076a19445b39085143e4abc3f6876b0fde1a8457487ab08f216a447984a7177e454ca7948f391e64aba23cc60f15d21644805837f08f116a61da85a916ce42143248a1f255e1fbc3508ae90f564d7c0cb908688f32efc49e84a708f1421e50f92af0fe21b2429d84a72c522efa842c3b50ca20b8482cc5e5253a3d2e19b833513bd2d9e1da8b67076a3d2c32489ed032e182c9ff50038ca24f24b434f51a0aa05bc7274f4b876a12ac47991588b530ed432885a922b21fb43c19107076a)))) (q (q (ReplayFast.packedGroup 6 0x181c1ee8ac88c970ce4a2a4607876a01a4254800304f61274000862d18320f7413d80010c9212045b643cf8ca6195c58c427b84f612740348001076a0b843249313079e1adc2ee86050672000c88392210fa2267c3ca9676822f045c56a4521824627da28bd2230fbe06562838194879f0f3c57a449d80d200041da86490c5a09ec4f68a2d024627f41eec52b14650f3e0918b4a84f70ed4170806900021adc4bd4195895610ec3af922327e61f6485d886e80d30f7425482e10bca19dc034855f0c92145c0ca8bc3166a285c10a860504f62dec91183b30f4909ee1dd86050bca488c27a87e1131246243ca85fb155e52820cac2e1076a01a41ee85e5000206544f9922309ea4fbc30286110fc2259c598932323121e54295825f2a0e185c0d9841f048a4d1ca25419585c20ed41ee85170bca00041e792230fc21f7c3ec91890d421e543c190bb29420bcc24e86170846280413d8b7f06d606521e7c3cf0c920b841ee84a90a2e17942fd84f924461f843ec91890f2a42eca508361093a185c20f9174879f0f74170922305c20ed41ee851700020a3431687e10fbe1f643c190c505e6148450a8935079e1844109831521f21ac2290c6052312541c99181f7294200a42f286770abe085427a87a9130e20141db83b92c2e4aaa24ec5b30c0a127450a45178a2e0f342548da90001145e1ee800105c2145c500827b16fe30bc5664517877e145c00086310c5a58b429484eb05c20f7491187e12312541c0d987d9218a049c03483230f8a0d0c2908317126a2c1c4aa45218bf6148403c82468a4304e40658cfc8a2f0f7417084a90bca01a4000864b0c622cd44f986050a2e186430b8261083e108c3088529078a259c20c8413164613ac2fd91e7073602241fa4517a92a1ec225fd079232d12a635b800087bb000435b8649143e0f74000862d0c924a241918bd500d22cf41da8ae90cae09e42548bcb0a0e4aacac2873120861a845df84810f5512a632483dd15d22f540348b3d076a18c41e284eb024e1edc398872f0d421e0c3d582f3182a2efa1eec64900020f742948bca87bb19242808bd500020f742958bbe87bb19242638069167a0ed4170855f2086129c60e8ae886cb0c049fc419f8a4249e2034c62d00d23464000406980020b8432486330c5a0ce47e783050b9e049c358850106ca01a45008a15248a287a034c64905c2000419c92210d6e0ed403483650c66067c5c18bcb1322181c47943658c920b841da862d00020ce491086b700d23f3c2e786b10bba0d9450f93ef079f14ac50943658c92000419c92210d6e01a427c82e100020ce43168fcf0b9e1ac428085d70b8e48841da8649033e2ba432b88b1094e51545df419f8bba13d49f79455130901a64c48bd509ea285a000c00100d2067c5c2864917d60b841b28317063e2cfc4c985fb043a48841e787b30e7e541c0d9911a879f0004034864917d60d9418b8b3f063e264c5108605043a067c5c285fb05c2179430c825f048e0e960d9877486cb00040348aeb000201a4170864917d6465c3f091892a0e06cc2f287d9218a1e540cf8b850c5e288417c860506ca264cb1f861886cb0be43028b071326186459f911d04be52d217cc6052ced0bce32a90da833f0b84034864900022fac2f2819f17ae470c21187e123121d443ca87e70c3a1e740d9825f00fe08b41228992833f0b84034864900022fac91187e10fbe1e0c0cf81b98c0a28820cfc06900020b841da864917d617943ca91890ada0d943f386a10cee2314461855f051a186430b80af03ee0f3c3d4819f0de21bcc3a086cd05e62f04a4381b92b3e2f92179c655095219b20dcc06900020ed417c865715d5065632986090b01037e108812b06262a7a000c649037201a41da8001094a304425784ad0942253429782e10bba249c49586310c5a147c9e7849518a20dfc32986010b021e7c3d086a10f1e1ecc3e891050ade186430b94c103f2020e0579324800325342978069037219240008c2d0876469c493892b076a0b84146812d23922ed406f80830fa243443368c110ca604bc62840838bba157c8c4856d0ade0d9c04140df887616cc30084d118a21ddc097878321a23042041c795025a10ec30c861703ee02bc21587570eaa1bd436886d9033e065406f87a908ba0ee43b280830dce056213ac43b214d0006000894c83e3065c868924119f10006000864900d206e41da8631277e45b46088501087243443e4874725062c82000c4c705c2192403481b90bba0ed43258bb5220a0da4aee87910f321cfc8c480030ece1d4c3b187b30fa2146c8688c11146a0e9413a859f18a2417c329860111e246ec2c0851707ba185c0fa839100021e020dcc2e124460ed41798657097e07c43ef878321a2192442686ba833f07dc114819f0371246625795c30ce90bce25f81f105c217943f091890ada0d9ca838027076a1f7c3c190d10f2a346c034866d0cde441c06384af05e624f49918617015e10ac48c875711ce1b4248cc42b0eae04bc48c86d0927b12fc3ef8783076a19b406390d100d2181452982f9145d21360348af7025e2c6a25fc6010cee0b841da87df0f061f848c485e50ca615b4336845324b612bca6083670f2a1a842c182bb0c2e0ed432987e10d42160c3ef878305c24624a6082f32a0e0a3425f80af264507c617085e50fc2) (ReplayFast.packedGroup 6 0x9841a18fda88df09d416b8c17051a50fc5e980e106720efc1808901120a04d409b912b0d0a17cc2ec81cd13620c6423783451cf111be2378dd30822202435d446f82e205a47578e590a4a457a1a9c31f063230f42ae8aa284eb11bc16b8c17039a26c4a0583532c1a15743238bd3287e09d45514353a8161274584827b039a26c44828ba1298e02046d583191546067c5208c3703da0d4a237c46f0d751276584846f187e0b5c60b827b17f6457c28a80ef1e36136478c446fa8aa2c240e689b10d6a30f418f827b18062fea16bc2d7187e131c35a8c3d039a26c418f833904f6108627c903286bb30dc0f6900086a707846ca42d78a260b5a16ccc31281609ec0e689b11546075418d81b71fc90b5e13d82d70fd644fc09392a317a50b5e3da8b08854741ec85d84410a1e21ac8ca427b893a2c2213ad0a91861073613d8c3d039a2c2435a8335187d073613a8c3104f630f432385f5039a2a8c10e8685120a240448188ff06ba1ad45848c3f04e20b5c16c86790cba180c88c87ef0fda1fac35087950e4212a42528ba10bc20a8c12f83430c36502c1818a410842109414486c326421d0461b81e124de1614169835308de514a151c27b187a44c41ae84a9039a2a8c151829704ea30c4a0e86470d6a30fc584865d22321fac371821d216e01fc0ac81fd148209c4252944f0fda1c8427b83b5078a44543078c3703c20b4c0b48dce89530d740e68aa305460a5c13d8c3d043a049c0a490b906860d1452090b722624d940fe83b51ce639d41298dcc854709ec61e86b5187e2c2432e91190fda1c5c0e68aa304e212a409390b9068644c40d98bd301c20a8a254c27518622c242fa821d0d0a241448084a904d20d0ca05830305124c8461b81e720022902254c27b187a1ad461f8b090cba44643f586e3039a2a8c10e90b700fe057c0708bd286bb09ec61e821d06ba0c0c144826f1612502c13a8c310bea1a1448289010d6a30fc32e91190fda1c841668a4103c24c8461b44a5ac1a2f4c6338c16876b03a4a1f92f286bb09d4618827b187a073455186b506862c2461f8a41226209c432e8b4503861fb439082cd059e07840778c372c522fea13dcb09093a09ec60b8b09039a2a8c13886770bbe536c8f88c3f0fbe1f6419c83b521760d7213dc1cd15460c7458482751862158c2ef849d10da30fc13d861129bd12761988a40890317ac8f843b58cca198c5fd9425186d0d760969651099a1104a2a8bfa86a317ec874427596120d4461f8275174208741ae8c3d0bf22f4c1da954b03664b643c885a914810ed61ae8c3d17a62c241a88c3f04ea2e8410e830714820d0c8aa91310fde06cc8c492d886bb2c241a881bb187d0d4613a8ba10bce09ee19c92270c721ad461e8ba1039a2a8c8f887d921765154b168bfb1abe305a13ac56b039a2a8c342890512022f4c07082750c6609bc31c864115520334584911d04f630fc35a860d187a167c18e8eb084f717fc2fd855f043a1a1432e827b182e546c3cf90e9093909ee32e81cd1546583461e85e5063a0cd49014275839a2a8c5e9855f043a0c0c1848323024e0ce461f8b0904e20d4460b827529b630f213ac1cd154613c413a827a86a310ec93941cd920a2404000828124f248840e68ba10bf610fc61883512c1a206c60b8bd306de07041ae83b5187d10fe93c8281253e557c8ea435186a2305c61e81cd174217ec93c8127043a488c3f087d9094a462485d84d10b6628f49914351a44230f42ef81cd17420c8c93c821d120a240409b8135077e44ac88e83390bfe2c2461f93f70fde1fac3ca916306a2488c61841cd890224044829279087e305c09b8135225617841e692210646000410e85f9268a045caa584db0bfe1ab40d981cd17a6489461f8c310c9e187a240d221064630f419c8480894b1f6483d87e10d4248841918281000210dc3109119187e4374584849d948243dc61b443fa4420c8c93c812700020ecc21f85c10bf217d461e8c3124461f6485d84d1086e11049128bfb0cca120658494db187d10fe2f083cd24f2049c1408901218606cc0e68c310ae22f4a1eec5e522950f3e95a8a40876b180c1d8865d16110b86341959c84f719e45848a410cba1efc2cc427597a610e421d8bfb213e305a0efc0c7187e128c607419f80020a04b1793f48313000415782ab0569045e00082812c5e067a034c3172b7900060c483b500d2045c25280010d6e09d4001419581de4b2a0c4c189076a01a408b84a50872195400082e10c5a58b419f85dd0cda1f443e591890eba15bc51f845c83130ed40348117094a19549f582e124460ed40348117094a19540c487472365062608b8649076a01a400086b7000610e40ef8b00822f0ed4170806909520f3c91187df0f06031c08b86570cd9045e17083b500d212a400183cf087e09ec0008631022e06541ee8189157e149c4f443dd832a0b841da80690952000c1e7843f04f60004240852707b91206000862d1465065617083b500d212a40018517079d045e17083b500d212a400183cf24461f7c0ca849d06560b841da80690952000c1e7843f0bca09ec24e8001236e049c1ee892d1a36045a1eec48115f90f3e13d80010a56184403483b507ba048c25480c70006127417086490902177430283cf16322e7caee93bb083e2b641bf91cc87bb09ec00086490c5a)) (q (ReplayFast.packedGroup 6 0x24ae2b285670739246e1f484f6896b12d406384b69083158c2b2859f1a1912fe04f80ab18ed081616d8970838f071c10284bf064e0cc44ff44bf838e0c8c2e9864106050b2e30c91230d19081616586410c5e12fc48d881b12ca081452382af10822b2c1868a66923712fc5238565163627bc3048563162a2c842f2825f0596190431786190f661ec439f91632a0e465c0d982af141d21062b18b150596190431782af108112fe2b2891b164212fca348ce7038e337c12889ee897f434c25f491ba8d2206c4b28ce704c227ba0e3c5630aca167c0e344bf8ac62c5416585d30c82170431784be9083463453341c7838e158c58a891b16420e94420491b838e0b2c32085630b8215942b4862f10361ae44b2859f161a34241a1834510821a5448d8d0119ce332c0e882b1045e019497e8c7319f6517225fc247055e259449a8a6685e300b42b4856700e6032c01041c785e2071c1658ceb097e0b6c52b44bf859627643208ceb0aca18bc15782b121a612fa0e3c1c705e2246c4954991927a2adc18b8a70927b0c741878b749257296418e89d890830b2c420491b8596158c2b28569103607542cf88419a120d0c49e41c785e221040e3891b062624fa48dc91b13fd071e31782cb0c820abc0d985d31036071c49591490612296418b89fe9257206c2b1856504be293452c85e512565524a8344bf81922982178c2f10aca15a40f68563097e26440f08cdb06860d1465d8a9f16d230bc5ba4a9f99b233542e9864106122a8454f815518bd2a7e66c82cb19ae19042b185690c5e2a7c55182b103aa25441158ccc954750840259496954319042e9830919b217041248153190a0324a108c9d007a05a463a4a9f851a50eca35499185e215941c18a471321298664f82c519b1291e2e986412485264625f856518a215942b18c450596174c32085c10c5e1dd491181b30fc2091c1579189138218ac55844bf8aca15a40f685631036167c66f8d0903c20d0cb4189c085e30b2c32085630aca18bc17884bf103627044c8859f055e09841028ce685e30bbc2b2856903da078417844bf84f215942b18c4518a20c5c25f8a609323158c2b28c451382264455842f18676336a165c6410ba60cfc1818347146a0d24a34856519be34046738ccb1a12220c12889ff13de20f417882cb197232a4068912b00da51ba1edc3db17d529066278b1f03c2295a51fd3071a3d28f62b18567284d28d62b28569281d246e2e986410ac615a43178a349107220c48d81e1108128d698f83089463310c5384a0f9642299c1888aca93d32b6c5c28bb302462cba4d8c31712e926463159667274126169a1808a92f7082c13a42058ac615a4102494d84a6063a49ec5c10ba6091c673862f0c820abc6798cd31a020a54115895087cb0f941bb493586364632496ccf7198124ae302860114a5081610281d0924f0a5c14c8fea91e723cc0e646fd84221bf2482cab501c22fa2481cab701c22faa47fc0012c5e46ba479c00317ad23c600181cc916b16fca6148b1800622d2435c3a7291921363288505018e06849f847c5818e19c23dec5eb27b2470a3dac42f0829155e021803d0aae10523d5c435082912961e284a48f4b18441dd841c8f3f183433195b88f1f17d40e194f08d9b02dc268449f807e010c24f436d86da1b323c0c6392a4d1d5e2fd93988ea744ac34180010c8a11349e880208e8f18dc94444d3876e134a382c0f527590d561dd83e506aa105a37dc0b30deb1b5c1a646f3866a0cdc4f546f18a0e143461546e789e21aea36cd60d0c660c0a324c5f90d29187e9da90328c0f04549664599a0723ab422c90408b231ae40e645858c1643c22b8c67b08765a7228bc1511b55134604c91e724d512a60b18e42894b184420e435d8fb242ecaa842d98bc2181413087bb2ad5073616c8c3f0c0607345af835d2d822c221aec1cd16be085452042d985b20d721cec39d07190b660e68b5f062e177c16c868a88df1a0cae684ea879f0c3c098922a86bb1ad461e42d98fb243145fe8b0884f7085454f42758aca158c2d1423386524fda0e6c905120207344d8827b04664d7c5208b0904ea30fc19c86b5060a30f414082d915460b5c18d835c840300040fe81e704020aba1a9c20903a10cf63ca833c84eb290430582750fde1e540e689b1067b178cb3b42d7a6be0c1418386330c720a242e385cf0446545c2c88355004109d61198b09219e14542898bfb2136305a119c46f036609d416b8c1704f607344d88339187e2c24520865d0422182c1a9833d01022e842f182610466129437d850116150cf61e781cd05ae305c09a827508de07f419c8c3f06a60cf4520860b161209ec29284a59012536461e43cf839a0d4c5208b0913622fec8af80ef1aaa52fc1308efe867b290458494c71b260cf40f08da7186e0b146aa915322bd0d4e0e689b104ea29041088339187e2c2432e846f03660b5c60b827b06a62e842f7808104c208d437d907b0e0a0f3c3de851503c22fec8a98c3688df09d417f82d7182e04d40e689b108de2e84a638081094a0c64551800109520aba252cb09067a134493d935d094913466d38d89055a34fc14c8aa2867b478419e84a489530cfc13a44a59af63554077816d17f614946d9446f85ae305c09a846f15461276000938e88df09d40e689b1063211bc61881b71482) (q (ReplayFast.packedGroup 6 0x223418782930b52115c11985f928ae0874446832d087a243c2ee957904be2f74429860b0f9e4df439844578466203c149826108ad1fde13087f688af2f7411988530466203c2d4823308ae014c02b826d005e06dc18c8fda88af10f4487423397ba16a421e829300aa014c015802f00ae115c176823304da25ec406884f04c20b6c8078fd90462365a4bdc29312f6098497f87f692f70a4c19994f48467115c0888293066616a411985f92af2515c12f821d29ea289a22bc5a908ae25ec2fc8c4292f716a411982930c162f74328805700b210f42d38c4700a609b44bd802b005e17747f093b31b4a406c14a8a34988f097cabc829304c21fea22bc05700b216a421e85a70ca22f74149802d005e311c12f82612af21ffc3fb832d08ae53dc14a82971d1d311e2d4843d0ca22f741498233188e289c427830f08ad311e02b80590b5210f42d386510526182c01685dd29ea18649d9832d0f66211439f83770add2f76149860b046600b401782fd187e0ab416a8bdd0ca2311c4bd87fb0bba09849d94c47852608cc19981110ffe59d45134bdd987e0bf4149860b101e21e444683132d75209e12f88ae8b5308cc149802d005e16a41a382ad10b2247c11992ff10f916a61198293115e08cc14988270b521eba413c8270526182c30c48278466178c4134a0785360a646d348af84c2209eabc88108b5316a443e4803868e55e222bc27326550a4e22b829285fb00b401782fd2af1115e000802d005e42d440c881d022220ca149c827102e08cc41a843d10621774301802d005600bc02b805908ae1fd4122825f1066169c149865127660dde14a837688af08cc41a843d106206dc149c233106a10f441885dd0abe19e4016802f0062015c02c88330b4e19449c4856f1d1e3fbc3c88457052508ce1198803103a22bc40c480397ba08ce1198861187e311c50388170636200a503c23310c230fc5038c478bbe180c3fa87fb0fee1974199831d2405200e6238827140e200a623c68d0fbe1f6438b907b188e281c40c881725c220ca503c603140d311e62387f490c300ac017821d280908ce119833729b6218443c9607238508ce1198c3f102e20848e187df0f0620cca74881884672f74410881d23861f6483d823297bb16145ee885e8b0b177c18b832d0b0908ce119881898af0c7c3454c47a2aa1fea621c21d28ad161610a8584987f00b4017800121690f4e1e987a8987b1fbc3ca88de986f00bc01885f30afd30c63018618983b0004b174c17806e03c260ac1b70ee9300e2f3860308464db4b434bfb8c4245ba5f7c5052d0d2f4e752829b20552e8e2af87c0974308bc7ef45eb8bd647625ccc17d02ea3bca5bcce2102f237725b6cf7b05363e6a5afcf3925ca3b9a5a5d41f09992c6674095c51e852b6618c8131286d28fe69f8e79028e399251ec10b1d4128d611887f6944f222c21e888e92f721d421e887c9093194c88345ed8bca17b4406484190d2212416d88ee8eb321f442c82db123d159e51390d0897f031c5a9443d8c8e10f21f2c023006a50f2051c0a328cd0eae97a800126810e8e11d921e86ef0a64758428f8cbe0a3a0f4c2db23b9026e27f8bef09f101ae052806b03d251941bb8c7280d7026c0358b4a8137027c0f4806b06ee31f2035c06b013602621bbc3ab12f507a605580ad097e2e64671806b0a9e339208dc5d10b922e8a024c841278a21045af804928a20f92024c04903d250e451a8c78809307a41f2804906ee046c99b8cb502c203246524377809232541f288410746051465a837715b231b21bbc04907ca054464a404987ca012429b8841074628f42b185670eb228fc1bb805f028a32b40a8933118d128fe42083a3147a0f9429b83ed02a231a23acc3e5009214dc0f48841074628f42b185672892518c08d8c03028e31a2024c8410ac6159c02483cd06f501261d18841147a28fc0f48b1916da0f9408682d5108228f42b1856728520dec03183ed28ca2de40248759085631a40a3815118052de6012802700462e8462b4b6d946a2de258ccb19108107a642083a30ac6159c0f48b6d28c631ca0f4c1ef0aca15a467981f503d2337a5b6cbd307ca2db442083a3147a28fc5fd83e5014a008c4208563028e0e6c51e85630ace50a41bd8063079a300c992803b286603246474c0399224cdc6584bd387ca21041d18a3d17a60544a244bfb82a20f925e9c3e510820e8c51e942900c64cdc0a38cac87470f941d18c7102aa33fa5d0cc5d2872318a1d1c3a317420f925d6ccb7028a32625d0cc9902a633fa1d1c841074617242e88ba105e250845d1c043082d2e8665b83e5029233fa5ccc0ab014a31825bcc03b007233725b6c10d16cf042c6774b4b815a31ea550c00315050f964208b4b15420f9405985c90ba2158c0ce85590a960e6c2094aa196ce2a8463e4b6796be21025a5cb4b10812d7e2b3856328f12d2e2b3856328f2332a59ecc5b19563302596c43908c12c662b1839a87cb018ca1443a38ac6159c1d183e496170d14358446d88da2c26584846908d63282584cd0f08e2329257ec11325992b662b1856700da0fb492394749543210455083a328512af6090819c955f0d141814aa38b92174420b4aa1812621042e485d10ac60e6c20b4a9f8b921062530c0b9033929361f484fe948f0ea4261493587d25322178c03d05e1) (ReplayFast.packedGroup 6 0x10c01e84150a5a0f1422b8501002601442d486c70fd61fc48b186c9220210f41f8852311c23bf4460443d807a010c2b68415002216a428086c70fe21b2421e88991dfa225a2d4c56d0022010c01e84150a5a0f1420b860f11aa30e43f591630b52440448b45a98ada010c01e8415002214b41e284170c1e235461c87f10d92115c280801300a210f444e83f10a47148c3238378887b108c21e4523808600f420a80112c1a14b2008c011213e148a1c4c1631be100462d4856d1136001484f88eb001e0034008882f0c3a23f430783888c3b196489a88b68bdb5a1c8cc94a08b53010c01e83bb082e183c84f856d082a140429185a88b871fac89f8c6a8b5323ac41788fd116e0cdc21d92850fad15b6485856d032e183c026804b008206744418f888adb00f40218417078a242c291c04d009600f401f819d2336065c8ce44578b7e171420b445382de0604776443d807a00fc7928e4b02d214f220dcd831f8a0f547e0440b82de05ac6f943d39a0e3f421d5c42f239e10549b2934e863703449ea91e68567104420585d8855f00041594293822a03d407c849126cd08ce88684c2843317742ef8b1283d3041c14c82e4834f01b426c813a8287017c02e85a4827f194432c8c22823b04741d540f784aa094c80340599c5a38941288e4080af09c416d92a680ab00640a1405380020aba018c06d2a9a4cc2017cab516e60004140836f061100b62fc82450492069c0e9402b867e489a004ce111f02094c7c64007a39654b2002c005000e09bc60e4007800e002440c802b09ea1fea015c80300590026004802b062e001a004c02b0012001c8cb87d9218a00bc3ef8783005a0b54a73402f90662c1c43c402b8056001c9118008805700ac42f888d0cae00b416a8007001217942af86770fc21f7c8c487830f8215b43398453110900b6002802d005e0ab2004c02b001220740188005111648cc3ff82610c0a4c8c0034009800a08cc02a8053005a0024017803100ae01640f480f7246604fcabc81e710ea0ab412f832505aa0834ac186050e46243207bc1e9000e001400080f7101a30dc3fd8801062e2c1c83c908281ef03dc003831503d208643d882f88433001c8b1868a83d300140008031106230dc91988210fea10f400383151032170c0038315210503de0038005005e00c42ed841b0bd900ae61f80048017383c12b8f7e800f001461f800b052603dc44f8835111e085443e802b160e1cc437f95791022001cab5402b8526223c005802b005e09141898810801700140f480312466002a0f4c25f052603dc44f8835000a204461f888f10fa0844189956b22e22c1a07bc005000230dc005c293106a209c02b80590b4e0a4c41a8605046624a4002800900ae30fc44781e710fa085419295830e122452002c233000a20f40058893052624a422b85a8801708cc00282931252177c2d4883d0c0a03dc005890903d2204c43088a32386108ca5341e9852608cc49485df107a1814892909881ef08cc41e825f04c255e4409400b852608cc0028929107a16a402a8053005600c402b80590016228c21783bb10c20fd440985f30636084484c8703027d002e1198005107a18142d4805500a6015c02c8923001608cc14989290bbe19dc41e86050b52014c015803100ae09b4409831b0422426467090151b320f4c3f0400b843a515c43f85f5221204fa002c00b000a20ca005c0050016097c1309579101d00160058005000f097c14988af1069001610c85a90016097c02a8007000a0ce4abc94550fea03dc414831b21321f7c38b85a900aa00ac02b82ed103209c416d80ef053a08b46a94005800a014c04c82190016097c13083392af216a402a800900ae079c17687fb05b60cc40f444578bbe590210cc00b04be0a4c015802f043220d41308245102108662ef85a90016148c1388457103a0c4410c44578bbe148c12f802b005e098422b82450ffd148e40c964110bd115e19292b083d338c41298ffc80171d642ef800b064616a40f484570672206440e827106225aca22bc5df06464ac430283390dee217a0f4c32310664ac419c888c80171adc0f480590cc6002ca2a838d0eb2177c30884570a520f1420990ff083e1f843ca861c88af115c416884111de21a4a8e88ec88af115c87f87d921764c8c2d986050d9620a20f4d2890a0258b429194550b521d643e788d710ce233c46481e9114d1f3e02a800701ee1f3c22091010fb242ec26585b326451f3e41688410fee21a23acc2930eb20a4c41a8055000e1f3c29588dd01ee1abc43e87f7866203bc78083471e0d1f3e149800500a6026441a860500aa001c3e78323067221f407a888f0e46245433187f3067e378a391c65f0e451f3e1498835103e247c35b891510fa241c60c88be8b5316a440b829310b208cc42d8055000e002402b834306720cfcabc81e7108603d442287f722fe3fd22d4c23310b61adc425829310b2214c2ef945527de211a22bc8b112010a4e35a8292887b085410987f485fb03842558ebc852710f411989110bba20f4302805700b2169c016829310b60bf4409957904be0d1c30c87b30e7e15bc1bbc37717a50bf6029802f00ae089c13081b704da3f82149c43d0466244449185dd107a1814016802f05fa0ab440982d510fe098432b93b2846716a422b823317ba214c2fc9457043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae408b941d005e0a3435a88f3024208742fc83b50d2a18cc913802b068a0d0c89890b7056e4d9410b80e1032e3a0210bcbe915d6288416d81970011048608b941d005e1ad40908bdf13262fa418c879705b62baa090c6b90d6a045c017821711e60a344e2881501c2209ca1f82fd1d86065c1d681211d01085ea0e828d042e42b4a1f9200842f085c070831901023ab44338db0842f2ea450883190df9045e27786b5022e2f5c2788b85005e2fa42f0842315d6288430293e329d1045e27884ef005e1ad408b80e1042e2ea432385f11766031c56d82cf84e20b6c32b837c842f045c35a82cf189200bc27782cf08c60384278828d0d6a19fc32385f111e6108c16c83b5042e0c644e2878f032e24940e38a57066216e424e8a4107fa543c41a43fd868a0d0c73a8e7d04a60ff46e645b9a282079a24ece95068a39ca10bc1c7078a17643078a41042e3a4a16cc20f043a0b62231c6b5163d0b664e282d914ad0df633887cb0eba1c5423192c505410b6618c82d8859f00bc07084ef018e06543c48003084616e20cac75f278e188422e415982da0b3a08bc56b09e213bc017828d0d6a071c33f80e1022e2e940ac89830f8606543198639050e0334b3e419593060c640db856b051a065c0ca822103aa3a1ca228f7c832b0ed418484d91d5d056627886b509de045c5d2802f043a17e456d8bb305b6195c06385dd03e219cc5c981b32a96426a08bc02f01c213c427786b506d2045c2fc88f302b20a1c14495dd032908d63af92ce832b23cc2f381c7124a0f2c21190eb0bfe4e2ca50415986d220640d992d90f321d8c23180c703be295c58f91531f7a313a08bc02f218e15ac35a84ef112e26d2017c1950d6a1ae447984230bc2045c5458a21093a181401781b302b2264a08bc6b90d6a23cc0ca84230bc2045c55a8a57093a181401781b3138a0566040821104c21eec11a4117805e065435c86b511e6178421186cb018e045c55885b90f121e0c86891531529045e0ca86b90d6a23cc21180c70002045c04081590f1616e20acc5e10ea21e543ce411791e6264c4a889c50846178414080c70d96065c29f89c10f121af43c190d1134100be0ca86b90d6a23cc017843f15162ad45338423018e195c0cb8cb30a7d00be10e837d032a1ae435a88f3032e00bc5558bdf18920a047e792790846031c0158343024e14fc3e790b70f0e037403f86e302b100be34986b90d6a23cc0ca83cd0bce00bc54588c7093a045c21181b30bfe4e2c3f3402f8d721ad44798197032a577410e86b505de2ad401782811f9e49e40d9802b0686049c96c87cf216e1e6406e807f0dca05621bec6b90d6a23cc0ca941d06fa225c9a28a8b1556577455a4897932626f4aee89c486fb1ae435a88f3032a065c1e6822701020df46c1945f298e209a1bed41d0d720f3435a92ef221a0d141be90a31b762a2c1b48aaa832b1ad444b8a7d170a00041408a1115b61ae45d28bb3032e306432b8baf0d7a2e4c2858194912f1ad4278855d0d722a9c5458ab503e2427c54a449d8502014c24e833f2a1d1f0e0db85011012089c3a6808f0d6a1f0c5088adb0a162e4c8a98fbd175d1f0e0db8319051a15ac2978227010253bc0eb92490f85224e13095590fdd223e031923e911b17842118c6e911728c41948333139508f605e823d110f4cd4a4148858ca2141434d45b18b6616c4b36488390fa1414904487f90fa1414b0847bf81de3bda352c65d10fa1dec28286790876132c2d985b70d4a1efc3f5487d8a0a1fc41eb487984f2359a43ac62905ed0eae1cd83aa90e3043c3674673a78619ca29cc5392bc2185a434d0d5082d219e0478091002a4b02394c5f30d0a176488e82230e520082430c023004e00a40128e8d1a6e0fb4745485f80da04e242dd0790d19216628a80ef22060bea018c05b00610bee28a90ce80270c5c00942d78c520bea002c00505ad1d4e002875286cb00141b24853800a57aa094c0050251213e002913888ef001423b484d800a5402425c0052c45122e002848a908f0014a9a4845800a44f2421c00522b5210600294ae907b0014a5540c3800a030a185c005061520de002937e906b00149904833800a4a52418c005235920be00290fc905b001488f4829800a2aa2413c00520ed0f1e00283c69043001489d45a1800a168240ec00521bd206600290c2804300140104067800a019a40bc6850d0604f2363c60b0d8d204e1ea8d5a902308bc1158d8e901f092410f821d02711f363e68333065a2b1a3e4d4e927521f22406c6812c71200e31f86370c7a18c4b2b48019e16457c7ab47ff8a5e213237dc0b50df508ce09082328ff70a0447f47818c861e023e3c003106d1b1e32d87c68cc3198436347198bd21c623fbc63d0239028e01a80a28feb044c0ce47dd8a2249321c0c38f07011f5e140805289a7110c2694449889254fa252c52909491f3e000923a8eb3000491242b580020ad2158c00105611936000864c8aef00042bb4723800247a2384c001263d1c0e33b94a48def52cc87046cb8ca62e7a363c44123b518762fa939a8b530004a86456da852439a291c667110d0b7618982dc88af031c4df436f80020dba21ec273285d0f2e2e283ca802704ac13d40118ada0044021803d082a14b41e284170c1e004c41788fd11a61f743f786a121ee21c2009c56d0022) (ReplayFast.packedGroup 6 0x51544cc84410caa129c8dc433d888e203217ed22913150b0e21191a912f9088632a87a10f064ab42c084670cd900be18c89748013002435a802f0d72045a004c6b90011015e1d085a48013002435a822100ae29f45d982810cae0b0ca0e83eb268a176c19e42c3844200bc27b41218c12583a02bc02f044213dc1108009005e1ad4a0e8121283a015c11086b507d64d142e385db05020c2409383b305fa15c416142fd85020ecc33d8657053a0bf219ecba91422260c14787b305f10bf661a8a45136a157c3028211051e16f214ec3b3084617a2090ca9d154e2a2c555812114f9088635a88f300ae00bca7c800904420bf414e843f0c8e015c35a88f30a0e17dc33f812d032e07c4510899306622d0c5f281a51782129c33042fd91e62ad45f4843f18d6295c4e287790543181419e42218d6a23cc1108be9087631ac52b90a70ef2077c35090f72c52313a14ec1b71515088635a88f30a0e00240968197044207c423a8a8a8443195c35a88f30a0e0f34004812d032e07c45458bdf118a230c5108281040217741988605044212cc258828f0dd61ddc3d9818d09a60be430c809504a6264c12f8263043a488485b8739068a0fb47c3428f8e7e1e0c2b7866f03660b540294221996614ea0f8c0c70ee5015e35a88f3005e30ac5e68a3b29f2306461381f12c522fd2004c02f0d6a015c35c828f067e0d14004822105fa30aa110c5f10c8e19fc47985070cf6045c138812d032e08845f4843b18d61dcc3bb81df24de06946274221851a0b6c79a8301287e43a473b80e10441045e4798b03163e06dc575400980ae0a3c1a2833f06861ae401786b506fa045c0048b0315b617fc58641178d6a00bc02b86b9051e0d0c19f834506fa30ac0e68bb30de20ecc2f340098d6a00bc35c828f067e0d1416d800917362e9450885072a3a2ebca7c96290af5002616d82710d6a00bc02b86b90c8e0a3c1a1833f068a0df42f8856d183629141d985e129f216e40968117136a087489890b7036601fca2783d900121d3c38b829d02a60a822b6c2db0be2191c33f94f90b7215b42ffc3b30bd3141c2f3c12d032e1e8c267457b8a5a4a5a2b6c1c71476065ca8e80091f3a309c05b860f00ed0886510951d17c906963079629228a4af400f8221034a166c2b6857e86fb17c4323867f06fa15c416d837d038e53e42dc857b17362e945088507025a065c79a80091f460c04159457b8846306c522951d025a30ecb148bff0a5a03bc28888008ae307342118bb287fb087485b437d95b6108c58640c1911e10d445680c106990b0e4e2811714ad0a3ea058057283a191c35c85f1051a00bc35a867f09ee5a7c1478c2b262a2fa4482843b06fa0d1c1a58b1f0586087494c85b9047e0ff423090e91481118e73d81551a81118673981551a710ff67538e9d057e3a4a161c271051a545c4e28361063211847538c891d3a1d6c16186d486fb1ad40178057051e30ac5f4843b051a24143239315124a5a7ca0e86b909ee502c2f881c707fa0df458f43fda816191ca0e85f10cfe0ff21bec271051a545c4e2836107da0c642308ea719123a5c69f875b0eca1b54116871b05860a72147c6b50d720bf414781b711e50a3ea05828f00ae507435c802f09ee191c2f886b5038e19fc57588c706fa0ff610e9227216e190c1448829010e0f841f680210af60d7c2c4952886fb264c18c8a210662098480942fd80ae1ae401786470be21ad417e428f80ae1ae401785f10c8e1ad414782fd979a2c0c06380e1059d0a3e02b834b068e507435c802f09ee1ad4479828d2816191c2f881b715d609c416d828f0e2a0bf4a8b899307da0c647cd829f02a2369a17ec21d253206cc11f82a1053a054c0ab8d78851f2bac125c7cb29d106de21d89a88243141c47240578d6a04845ef86b902421ad40db802f1892015c58a82db0bf2087414684f7076a038434a8ea30c6600aa0dbc6b50242312402b8b150cae09c40178c210cf617e410e867f0d722f7c063843b01c21174874875b2ab63112090c0570bf20874146802f0d6a19fc0908c2b262a2c7c13881b717d210ec52b90e9051e313a0dbc6b517661ad40178c2b076617e410e8be9237a1d8448286988243015c090824b03661ad42ee856f0f321d8c0db8aea856f181430b41b78d6a00bc581843b01c206da125c6b5005e2c0c898825f15d617744f7843b01c2181435c80c708ba18643ca87608243015c17e81b3024106de22e86b9018d0486898825f0bf20874125802f0d6a071c33f81210c661a5435c910909ee17fc1f04121a2620d0c9134057805e1ad409081b7184230ac18c8056836f048435a82b704e206dc62482db0cae1ad418c828d17be03842b88c89284633a20dbc55f056e19ec0db843b0d720df406382db0cae5aaa1bec121056e09c414686b5120a0c6438c41b7824206dc15b86b517d20bf616d865727110ade35a82b708762baa15bc2b70d6a2baa16cd3ab07b10ade09086b50d722c540db8b1f0cf60a3433f80c7056e2c6c16c8adb0bee0c6487482212c52075425e8fe885b30da48e392d8856f17a40db855f0ca618ac33987910f321b543b1912682431ad409089c4842f1ae44da41218d6a259401786b5135619ec4de855f0f9210ec4c941178bc619ec108860504c2186c3d8913f0c4a1e9a02bc62b0f361c6c02b8b02805f)) (q (ReplayFast.packedGroup 6 0x1ffea0e80c109e2466c027805129f2191c2f895252a4242e41f6834307f91efe06387730a5a4ffc79481611ee51e3e21d87fe85f30a243c040c18d72002442488930f7e229c00485f10c8e1ae406082f91126212410e83d90fda1e0c68a8a7b15ae28343528b97076a1e3c0cb80e10b7212740f091531755229e00486b9112621243df8b8114022b3497f8a7291270734478887f9506285c97f8ae08f7f00243df87ef07b11efe3df800885f31ae400482f910931bcc28488491e95142619b89dc85f3002435c82f911e21424a0d80c70fde1fb4aea87bf0f06434456782db14e914262848af3171e14348ac87bf0fdd0be6a8491190fde1fb439082f9039a1efc5c042f9859a1efc17c8b768f7f1e549d342f98a1a129c5628acd112629ca166ca8315c2224c5dc40c18d7200240608323059a0be40e688f115062b84328941b177203bc16d918285f3180c17c950922321fbc3f687950e421efc43f8acd14e62ddc449c0ef169d21fe3ca86030bc2108c46b861b10fe09849a6892490ff237450a47bf931e2e0449c8a1c85f3180c17c8509133a2bcc5c78a2b0a1a45642f18423112514262848c390cb6229c3f684230ed61efc56b42f98ca2506c170cbf70fd90b3632385f10d0a069406083230d720024301892305fe0b84a8491170fde1e5416685af13120be450b42cd8c06542488b87ef0e16133c3f5913f0fda1c843ca812710fe1d9428282cc90ff237443f8955128624344c6487f91ba1f162f182f8899f263c5738a1d2b622f82170c1270c06191c2b188f11266133c38587ef222e193c170813e899f049c47889330c06191c2b184cf05c2193c88b87ed0f061f14211850d032e4bda424c92911e11f1643f87c5109229e416d8ad490ff25fc5d58ad72b622832267c8f110fe133a499c43b110521fe478887f0ec224a606389258a1a2b123b0caff2b6628da267ca05172e2b4460c8b94859b1d943b084cf099a0ecc3148b8114022b341668b7e9247507435c909b09ed1f5647e81550fa903062f8864728160304483952506ae1ae492440c1a83a1ae406084f6923f2d1c37949178cce126a484c3d72d0e1bca1abc745069a533c105857c818350742f886472816545ca9d83572a3e516c35c84d90182173c98184128183507426c85f10c8e502ca9d801d2a2e516ca8f86b906061e040609357297a523a060c5f10c8e502ca9d801d283a1364a8b945b0d72547c0608909122b549402e8911a3ce1052487c6b909ed1c9628287251109243613882cd85b6078416649098c1e1a1418188350c7256e2483c305060e241c31c85cf2b71241e85c800491af180c46b88849203384c79b81751dc923fe0a6814f1a6923f68c98a3e91df3b3c79c81691bfd23b6476817b02ca05dc6ee48ed96be058c0b08de6915f23ac457816102ce37ca475c8eb115e2de2475cdf71d8e060c7a248e587aa39222d8c43b0a0a16c4b0548d191a20e0a46ec8dd1432143450e96870fde1e54a0e84f1274e280246ec50d143a300c8018a01094e13c484f8a1291af108c3f788cf8bc24f5a464c4410a221332463c5630bea1762460d27122a9038e06592e8818b0404062829701c522fe084810d021e39da458d36720e50b3e16185f30a5e1a5c35d80e10956191c1678958915f058c5cc47ad80c21eb2456cdfb1e6605a476541af8c8a06bc2ec48a7894630e428490c09147128c61c850914a1227e7338f3902a235a22decfb71d6605147b4428b802e0a2a28bc5170b792276076919d02c205a4704489b9fe60a6481744338d2e225c219489984e609e453344338866268a44bc8970a0a14244ca48979356140c4d045bd8b7a25d2437c14b028e39ea40cc0b500cd1dce36a877317fe144460d48159b8e3dd40a58ec090230eec406c60f082d0896196936e835f06bc112828b802a0a2a400c7850a751f0e138865d2c151eee84b83d68efb010410180668bff065c635812d2b221df20d4c5ff2a760dd40d446eb90221baa3d1c15702aa3a0a3d0ceb5206a055c6dc44338a1e265a218c4330862019a3cdc5c50b7e34423cbc7970a0a14245464797952e143c547478b954e2a742818a948ee7144cb0944639fda118c11582311b45118e5d08d9085fb0bf49998d7c85fb0bf40a984628ecb2b7c5e389872b6228523b0d4ed099e2a0239fc3190e3736cc75781511f611c664458a5a8e2b017c032826c8dd73f9c1168dac8dab1434285850717e915b619a83371391145e28b856c804f00a401380231b191a661958337159519ce4ff8671866a276a166c65d059906a60d4857e8c4b04c444145ff803a007c14545e99db605a470545e7959609c453845bd866e24ca2bdc337139515c60708ad88adb2594192893e8a2f0cb4194893085af425489f8131225e13342dd82d689a7196c28a869e88cf45ac1ecc50d07ad0df67f2902705323a9a17ec5171d4d0b0e1ec89bb06fa26f44dc86030d7226b416189a50a0a22143f687eb0ebe44fc4c584ab087621bc9ff42c387b226ec35c89ad12ba0df44de83350a1a065ca7187f10d920bf429e82c313310f664ae837d037626f21bec37d0d6e26b21bec6b513760df44b791010fb243140e2895c86fb0ce41be945513310df61be89a506721ad44dd89b9094e2d4c68289b686fb0ce435a89bb137244043ef87d90fc61dac85d86c90a0e) (q (ReplayFast.packedGroup 6 0x191214cc2991ce239dc14a8e7884ef177c2f1827690b3177c9ec868c9033009401480231a85027e04f881886af05ac0b48e3c807700ec1ab484987220e5478e40fd81fa39540808e76906707bc0f580da871b0e345d3409f8156027a40cc09f015e029c6bf480b9f223e640c28ee08fff1ffc0b081671e5d1ffe76e816d1ef11efe03984188f4305ac0b28ed48e8b2c3c5a98b108afb15f43a245738ae6386a3cbcf6502c23c523c5c1771e6d00d601b80348ee738040b48ed08ecb05c46ed47618b4a167c10495de88a737b42298f148e7300dc39c448b8156122a3a2cb5f11da37dc0c08ec681430284245473f82c205ac0b68f6a8163041405840a1815e028239cc03b00723be201ac039006a377a14ccb6d052e0a647be4729806a37c2386c70d1e9e0604765470d82f605d478045fd917e28f207ec107020a03f477145b9807a20622cdc1f51efd15f647688ef02de05ac6ed40a5864e27ba04fc09f014a02b46ce409f9aee02a47c9409d813e383c04e8d76899b133470d45739dda060c7e344cd88a63ed224ec16902da38ba058c10b01fe395a033c03d0162019a245d30b261238aa23fce0f1dc2060c7cc409f814a027c69442cb8bbe0b2a22bce9104ae374221cd30d232d0f062b985fc8213041408442678e1a099a050c0a11c350e7e0b48ed486e741ac29b906e86af00d46f542f98142029c69242cf82e205a47974109821203f477742cd81fe043472e429b84a209546e7424d8f2e1e2a111c33b069907fe014873883b70ca419689e283931a04341852c834b17042e883f4824b36040a78f4081e336147a2814f1f61036e06d80f103e63ffa078d01101b707d40fd8ffa81830a5c14d8fe2812b07fc0f3407d801217c432386b9283a030427894f9024a11942dc80db076a088c03e81c906860c1c0939629001224243f687830fde1a8404a407d8012191c0d281250d72507406084f129f2088c48487ed0f061fbc35080db076a17c42dc84650ac61a1415983bb2c521764206807d024e02560788095039a2f441668ae0812b002404a824c81e3002448487eb227e23c4951824c80fb0c2432182892cbe00841e0807d07da545a04ac9090fda1e0c04a8be115ca53a4543409592121fc437686c90fd644fc3f687830fde1a8404a8ae71182287204aca092b5e0b344ef8863025a26bc0cb833703b6062c0c684450a7a14ec0818095084e03c2166d4e92d22273a126c00912121fbc350824d15be28545e49691178d0936301819727fe1bcc57f8c23153228dc0f080e10939088e28688f10a262f0a0e4c125283a030427894f90d72002448487ef0d4207240e688f1142e2b84b48962917a10726004812512121fac89f87ed0f061fbc385941d0182036c1da84f103920dfc11186390c9e199c181830906460d1409382cd07da4c0412642cd8c8e17c4a9491d2849b0ff412692a3131a1cfc543424d8eca441c3b042238392191c0d28125283a030427894f90be2158c11188330c860a244148729059a126407a806304990b362b180c1034a20a4a0e84f129f2191c1448729024a1ae42f8839f098a0936030824d07fa0fb404388472a410936a9281cf0b1215f2111c1c90c8e0494a0e80c101b60ed427894f90d7217c42b18685267e04ec03683fd2a2e547c1f182230c860bfc1669447093209341a642cd81ea0454089834c84471a141818645068a11fc38d87a31b8a361429b8dc08393036c09286b903920be4184822300ca01848b0422383920024323812512121fac89f941d018213c4a7c85630ad61a14093933f02761e04036864507fa10dc0e784cd08c6261c4d382cf128d072606d8125283a030427894f90c8e17c431c866706120724a9283fd07d24d9420a41c980ba50248f383e30829036e32381a5024a507406084f129f21ae42f885630d0a173c2eb8223043a1ca441882890c8a199ca92805d00c2492404c80eb06ae0c0406d848b092252ea092d41d018210e4a1f84f10d6a1ae42968773097a0694a7c86470be2002448487ed0fd61c843c1913f059a115c092951707da07243d086f30ada194488394e90f7d0726a0e80c109e253e42f88647034a1ae425e8439287e115c092951707c6547c35a91330a5a158c342830126d243a448a4125a2be5074278913329f2191c35a85630d0a087494c81c906e6489c1a28343024a0ff41f68089010e474c03380210b3619a499f4373a83a13c432385f1051220a409d806d07fa0d2c092882d06e647b406183f488af50740608439287e13c435a86b90a5a1dcc00482d5068e0cfc36b8457244e0ff4144880a88af525c48f87a08873507406084f10d6a1ae4296877329f2191c2f8800912121fb439082cd08720cfc3a2890721725492166c8f1142e2b8419982cc887324243f5913f0fda1e0c2dc8603087203ec07c80150512016c1848099043a545c1f1948e8873115c21c8d15254a2bfa21cc4bd0cba10e406384a307622fc222bc7bf08ae2f249458bbc8f7f2b7c9458adc88af12f421c84a708ae29fc09682db1ead10e6794900d058a40c2166c1cd11e2194416641a58012180ca0e80c109e21ae432385f10d6a466c3ff89070646069421c88f1116d10e6028804d098a1efc45e88d910f6128c21c87dd8cb621623dfc03f0ca2445c3f6876b0f7e22ac43288b3094e1f720d2c6850349) (ReplayFast.packedGroup 6 0x272432485f9268a18c4aaf8347047a1cac270806d07e21b5c4558373074e08321f8d55f0e562f74a0e842d041a224a1aad365298e17dc36c83f10b9e0d5251acfd102a63b024e4c6bb1392296c51a8b4f06992db62fb95d2969f507438a94cd06e52c66ab98b19172e583251ac343283a1a0c19d8301163217dc8748a3496332d3c09394c716da4d3458c4b97800250fc5cb872b25f6017ca4b4a5b939214d427086bb283a19249a2863314b60d34913826b287e55cc395806d115651e41b94a5b8bf2507419d90eb0c1e28d62cf83729393296c35d834d17ee272451a4bf794b61aec1a683c50d0619242fc86311392138c20185d904761caa52dc3c50d760cec52d9533141d296e32485f90c6243ac1a184030479283e39589c9a66e50fc23a888e8d131a2481945b9941e16e452d832d1391296e2dc8a5a97c330f41eb4bdd817a4cc22dac05f0b692db68118bdd045e2db46c14bdd9b8608bc8108f9486e70dcc7e943f98bee0de41fc40a5814a19ca5e9c56d1116299a5dec1011ddd2ebe5d784ab094628aa5d7ca1d094e284a5d5c71526ad2ea67e98e5102d23cb258ccb1902aa3f2a5d0c97d10ce247a34cc3310d310f6e1ed8c52973f0c7c4a04b9981961caa11ec68309c614d42e6823d268d1c7638e89fc972f50fca63872a972b180c85e4b7f845a3df20efc1df1782129c2518be889d30f142744b79a0823ebc2999046969f41047d78537207914d65bc8b4f0a6614d48314b799f963f442988fc496db14dc6df4b5f843600825a7d0690a6e41b211ec23d10f52d2e065967a831307040c44b199b86531c7b84a419c420604779429b8536290412882551a4d29065208d2c85370a6c0a58b1904a209546fc4b199bfe094c7a4429b85363a541298dd4961b3cacae08f74960f05ec0c08ed896072c0c0b581691c812c0e78c816f1be12b7673982511cf50e3e024838f1a252b5601e804308292b4672781631ee91f6e3ed853a958b538c56f47db8fb6498a555d0f715d52aa600b96b6953f177c8964a8da9ba2a3479581691c9d2a5e0be8e148e1b1c3454b48eb871620423b2c1cd00062dea2f4c5e91c323bac0ba8f3c8bd317a470181691da517a60b181611bd5179e2f388eb0bd205b43b2447f826611fa51ec0cf09f122be13089748f43034497447978f421e5a3fbd4b92ac517f69258a3c820b04142fe45e7824e22ba21cc5e5087107e644c85e683d307e40f442cd820a0b321dec3bd2cbd112631b87f687870f0c2244a9d8c0a4df23cec5e10f391ef630087bc90a7199c4294477800211da54bce291bc205dc6fd42f7865e0bda547c337065e19ca546c16d02e237c2543cf511fa11eee0b381711c111e06142878085ef1eec17b4a7facc21a2a53cc1cd0f8e23ca528c5d1153d29061298d94936b0eeca484897a71615ba219c433112e26d2192c7cd14822dcc1928b1e94831f3452b4757a89e1d5c3a14a3fa08e3dd40a48fd092fb28fc4be8e81029239aa4beca3f02a625f251fcead1f5e05147af4a3d83fa07b4141805290d320444344a35a97e1caa518d3750c35289e2ee85e3058528266eb8d2f029638224eed0b9243e0c1a434c3bb269e21a41fd4915922a27740b3816d1db124567a18ef102f23f4246ecd611a9e05e46c2482d816e479a2fac82d281912765b0830f15490b3e167957a88ff10ec5a540ab893a11fa04ec0ab0139127624e955d1e09165e2cb94dd02da2452228c5f511b90d6e1ad845085f30a1c01040ab81560be2502c14b029a36c247fce6f02ae35ca245c5fb0491028624580a0873f23fc5028163073d281670281611bd903de07b8ed51c0a06047b240f7940a03dc6f64a0582f605d478a49999c463d1c0ba8ef4928705240a28eb08987014402684c28ee7385c3b9816302c237a2456c8ad1286058c0b08de09287383c0ba8ee091ff3bb470d81751e7d227647f8b188713250c44e8389233903de0bb8e3c80b303dc02c8999203927767ba81611e5526fe71b81491c111efea79919b02760f1c3df49bd9f8a3adc0a88dbe93773bc40c08e1e93733ed477681771e7d268e80b89a31f2d248e4dc89231a76055474b49b99f1e35dc0ab8e748e730eec2fb83f6859f0b3c39c8df4927353fc899492382a2054c6cc491f923e248c6d881471ebd248e0a4892281fb24e407e49b79ec63ac40a58db4935b40647c7816d1dfd26967e2903d02aa36fa4d1c1551b41266612b8ff69317136427d497d829a3d0a4bdc841056125be9a3841892bb1adc25e484987222124a3381691c8900ee01b803a8e7305b472944c180be016c26040db81b61ce43684943913a3b6247fd1a31cd6051c6a348fd9cfa055c6bf47d58faa23f447f95ed1cc124e6aaa8db502a23ac2494c15302aa35122dcc30f063a2b22105c20b0b71249620a85c50ba201da491c1551add247e7d78d83029e3d0a48acd5b02a2397a486c13d0af903de07b8058920f094412a8e0c91df021c044949091db042c87748dd802e074a46ccd7f029e3cfa46bc23b0482176245ec5c10ba60922459cfd31b92055482448aba9220232453cea9028a3d6a449cfd32092054c761487b8b8a493a2dfc5bf2cc51cae43d872b1d0121eeab3815502a6351a395c72b1b0503f67d98e8502ae361a058c0b101f921962ee93c30cd9218e2118a7a8487090ca44428b8516)))) (q (q (ReplayFast.packedGroup 6 0x17d62fa834c8b333ab481489270b311d5e1fd95450eae522a58bcdb118e23d7a569d0291d4605347aa4a6f8ca2299632c8b16936b0e6c4da48a7a83a19240e988a6917f17e42fb94c6890b12148c848a7a68e4bea200c401092d1df60368d03011504267d98fa5052e3a12081c10915a6040c72a44b798f60d3436b89dc820f041c25b90668b1f1df42c781428edf31d4453410787321dba082c105117e041a52ec1fd228925bea5a896e92e729bc4b98b9e87e304341f8496b9f5a2dfc7ae46a592d63b92102ca79061e297435280c704091a8e5448ab514da2a643518a6494bb0c3c1c186a50ca6297453b886516a12976329886516d11a961928b3b158e2dcc3528b5492530c9444580c714b9081655d8b3f25fe27ca017c31912520c3c102802e8e33145c18983190e31042e646904a820f3e7c083810b1cfd1dbe1ca905c896f0e5c82d442b873210ac3b784b6991b3b140a98fd498ef31dc7d64c899f4e3d640a28ea6914f229c7d54c7b869a1b5c63d9496990b0d24a1187d4975b4cc461f94c692530c3c18c895291fb2eb449488fc98f731ec913496b9cb205446aa402f86320c3c017896712e21e3c4b54b7f828e36ba41ccd7b16fe3e3a14ac297107103060608e89052a3a7a63ec39b09352eb67548bad1f55236663e88d9029205546b54c7d9b5a3d6c0a38faa98f70a94a7d4c798412073a63bceab02a236ba63acc750292054c7344c759e7e053473e4bad82a236b24a1cbad128531ce0e68003142d2a8655081cc8da70e643694a4f9ba605146fe40f381d603a497a80f2896f0e6425b49cf8a6614c47d545998b32293c4e7414b9ec23abc0a58db2874702ec1d183e098e3052c7564c6f9d2e36640a58f4c90031a7c040934c834306844004235a5e2128c11a42d785ae1faa52fca8114d2048c52f4c43a07e14dc7d84b9f862e2e7a017c5ab005d3086545812314cd1c7638e831d062e272a4a2c945188529be4b98c2114dd25ce18c830f063a25ca623cc47063e0c744a8420b84161062636c1451bad225e2ee88968e931d244464c69aa7205240aa8d6293a3278c4e894e9146d318e89087c498c3303416d8af498bf17cc03f95f4986f196c61b49818fbe1f8c3af86e525aa057c1b0898086bb0d7424040a9815210aa605d6911815251618e831f1289311e55b8319138d251e18f831d128d310e5498319133d30fe13586f4987b02a499242378bc609841088236914b22946154c3b9792044456f4c378ca219745794c35a8ee1052610c30f0626253a60ec67d04e64c5a60dc6512c1130663f58ba3a2c64402148c7830bba0a445d14c03862e29a25ffc46b08d23c8a43ac8752b290aeeb4895310f890886a6082bb04412e9e1bf841f078a2e9a5fbd5310c2d1c0e18e868b0e061f642db958889cb026c2724bad975a05240a68e84975b39bc0a98f4692873d8c4a18fb2974b2eb4664489f98fe3302133c1fb04cd21be44f886f1afa05146a04ba189e254123d1cdc11d7205447e3471b8e361e8c6c281531a9124ae8168f1b058a402212bc25504ae3fe220ec5c9125610725cbc7e300fe48625b0cb61206d2de67ac8ea7029636aa5b0cf6302ee3c4a5a7cda71d3a052c7a945cd8d0617142e683bf2a9d176e79b81791dc90d561aa85db1f712c9e23584691dd52c663c88f39030a3b1a583cd4f02f23582581ce1302fa3cda569c2cd021239fa3bec3a123161df20d2c04906c20692552c207039d1a7e34f8aa4940f34fc5038d8893732cec2538b308f2f1e5c4dc4aa596ee12ac5c74a6b94d6390478c81751ed129ae5838e0902ee37c202ac7cf00aa25ea52dca6b14b63c5c0ba8e3e94b705dc0bd8dee8873296c41381771be50d9e1b3843894d7381c7b381811dad296e0bd8826947f05bc0bd8f4286ab176c1aa48279c863dac0ba8f1a8953209c0b284a8904f3dac0b78e0a8bb7176c39f8edb02e63b3a3c8c17902fe3b9a34fc4a709462e022edc16502c23c6a151c16302c23792143c20d0c5e170434a86ba841b083434f820d0d760734001941d0bb629e400486790ca20a1c5e18bb90b5e2f3c2208a3f2d0e157c507812705450a1e0e680090ca2000ca0e8827026e04d4a7f80210b5e2f3c143968715c22d1c39182db15050a8e15187ed05fe2d1c39187910f8259c45414a35946a411a43fce431e3605a47dc46fd908a0ac234fc1cd11e6000c28a8bb88bb7083435d8a5b039a00243288003283a140437e83eb0502428c2ed83230d3e1c8c5e746fd90fe0734001941d13122f3c5418319270e1bf44f2487f80120734001934510fd296e1068a78941f180cb438b470fde0b543ca939f069926ce0aa8d5a8dab1b5418e831f129125b64d9831f062e25b24d9c9b306262d824ddcb03137657da24ec49d062e0c7453549c9964e2e940888ad287e70fcc43446d9a57e2f3a36ac9b306322a9211ecf1f02d2391a106c20d047a1b6436a8a3e8db308f429a86bb141e08f45bc820d01c61b5451a43f182060fc21b9c243017a0dcca64442da83a4d1401643f1821e3b8a07fc10b01fe3c221b9d21f07bd0d567a281771de508f6296820d841a08f435d90ad174108f610686bb0c9218c4274420d93921aec106823d0a6a0cfc2708373026e04d4851940b091a00841aa872a86e708f41a3853509c22c6211ed5332abe1caa106c6bb283a) (ReplayFast.packedGroup 6 0x1b9caa340cd805a00bc04580bb04d208fc11d824112fa1aec34882332a3232b205dc02f005a022c05d86832ae6138426c84df10be52fc998800f01a208ec06685270d56081446385650b3e224a066c6830d76206ca0e864911ae18b420188ef19a20fc4143408b8faa1364395402f805e0354066942301aa00bc016868303521b5c0d787430122022c90f801523c225f48568973113e0f8435582b314f106be0168529005e06bc36b81a901aa00b4341897d0d7642b4349869110360234aa7860f0032005ca5a9523194d06be031806505d906ae5278e12835300bc19f80d510be034401684d926ca26ea06ac02f284603520b2c16b02ca3b3207bcfa71e1a05847ac40d58692221c8da87d480e32644207871c805f00b4294802e80df1abc1a6402f805a1a0c1119249221a0dcc35d90ad296200bc05c936525de02342fc8019002e01c40378375048e31941fc9412805f0a2c1b9802f11fe26da017c6bb005a0a2c1118373068a0354348869309aa135c856802f221a49242d385a504ea52c434181af035219142c395d6805f088c88692490b4a09d435d802d05160dcc1a280d50d221a4c26b90ad296206ac34182270b7e0724aeb8819005e03dc24892ec81ef044c609402f805e20342c78035052a1c3452d80f703f602bc1cc810f0e210356a0e8451022603542744451a4924434216c5a706ed0fe62d285a7101a162446341af901a16242c681ae86e7088c8869249005a55cc26c8aa907f25264a388373114e1aea1b9c02d0d060fe411194992492217c007914926ca02e455e8aa909b21384886828b26a6100c1b986bb283a0d142d381e70b32415c02c8bd3061e19ca1fcc02d04460a2c1fc842d221a06ac92484d90d7650742d384d90d762db42928a791b92200482081571d7910b626c842c87f300b426c84e12ae6088c88694b10d7650741fc442da49210b435d440f865a288c18e857a87e3334463e40ff87e203fc5de8f9e859302642be42b3832e2402145d445044508ce2b28683078a4baa0f5c0cb10bd02fe05f9414824b25ac0928155029235b20e4c24505920922066c0b9023d00b609e802d0a5a072435a86ab019a49241a581eb288a08cc059828b0537321c122809908a201da119c0cd03d600b429686b50d5e0d2ca228232851725cc27c8b16846708cc09e84f90c3e282458b8e9b04aa12745d7817b1ee107ae066813d005a02e43fa93650a5a1abc535802d0a5a1ad427c40cd805a14b435a813d019a13e448f40cd819a00b429686ab0d6a072409e81eb26ca0a2a0f5c97d03d63262145c02d0a5a1abc2074205848202ec0e4954f0776235a0f5c4f917490336016852d0d5e04f41a68c8526ca00b429686af069a4f74016852d0d5e2432016c0cd005a06ae6818abc805b14ac0668349068a0d2c8869249051619fc102802d02261fd4248848f108602cc55181ab03d64af42d38647182507ae864867f01ea07ac00e801b26ce1a44632842d06ea166438c861e83572a8c33f87390d22304a017cc8d169d00b6066834b068a0d241458205221a4924016802f0166067408c81ab257a58842d341ab827a16941bb402f819a0a2c886834b068a0d240168205249204f4a2284f7283a169c14d402d840a4434924813d0356101420185f7077619fca1885d9005a23ec8a2402d94f217dc09e85a514b629ac34883e32a4200b42dc802f16c106ae2fb867f0566199c8a2860f2b7223ac48b90e9035601d441842b3834a51142fb867f221a49242d2829b01660acc03a809886ef23fc5b0429b91fe40dc78981811c750a5614d8c6f2ad2115c14a8bd2840b19fc886924901720674026820525de02342fc8019002e00540378835048e3194a9181d2840b02e43fa85f70776081434a941d0c5a18c424d83ff2cfd08162fb9365221a1a4448d83ed11d61d84886952101721fd4a368193027a296c07b870d0b72184c5b08377040916e653c813d12521a8c52f812d1ed90a2e0668349068a0a2c09e944509f22b4c58b85b90c3d245e1c58916851703341a280b90fea04f427c936514d5033609e828b0faa508c066440f827a274a066cc9f051604f448f8b690d261f5406690c90cfe32a465580b5081e104403b8635093532ae6548343051604f43ea89d3a19215f2244cc5919950a2e64f867f027a4d94145833f284625f4348891b0afa123c5518292851732ac64f813d12fa246c658897d0d224d9433f89d3069a50342be84890922123c551828a9963327c35a813d195625f427b881b07da1a4c33f833b069a0e8c11f860f2bfa32b62cf89429957327c35a90c926ca04f419d857c9953327c652c6b5044532861a1857c993f14ac35d4c99874613ea64acdfd02d23b32230c46102ae35d2445c6571115324610e921e915f22bc4ff40cd8c6218f431b863f0199323e49f896503c2270263ac0bb18e93236646814f02ae398a646cd3d029a359247fc8ff029a053c6a54c7b98f605540a48d4c98f7353c0a78ec698eb0e8caa7485190a240ca638c0eb01d2016ca3e4c439d463e840a99028910f0d2439540bd817a221a5cfc345123d2996328865d14c92dfe5cf8b7f1af12e7e0a481551ac92dfe0a78f34939f190c24d488b8ca62c6a2dcc3250b720b6c44541f783ee07ec0f98fd6859b40ec4e78c4282070b340814b69a5ea1f525a8c5d10b99)) (q (ReplayFast.packedGroup 6 0x53465c4207817601bc14586350b922c2c35d40bb817601bca26828b04a901be037834b040d01be145800500de206c1458207069219042b1856904d2014a103c20728d208ee6458cf5284251bc680406f848e01bc14583490592170402483610ba619042b4824924924a3c11d42c980de0a2ca368206848f081c037828b0ac60d242e986410b8215a4a36824906a608ee029800480df0a2c0379469040e0a2c2e985c12872091c665823b126a51ec244423b840e33d4145942104750ace6578cc2847706944c541d58c82158c2b482b303a901be03786ba840f081c14582ec840f0a2c32082c90476206ca34828b0c82081c15a800485db19041a482c98562001211dc28b28f608ea145c55105150b0e99b84ea8567081c158428b8aaa0a2c2a182b3052b0a5411a42b381760a2e2a185c905164d94a45429585e22942145d44f14a109361268433061a2d0213ac22b045e3172035c06b197a029c62d420780920d842e08569040e4a3a086c10d16ce331a134d24903a10956526881b12690436087810d197d08fe01c8037193908ee44f8c7f28b108d662c8b3c844701440258434841b22fc34a420581a2217a0f2c0c90fa907260fd859a835f003c02680e6835337340ab8d2482cb04f49978fce820f031c4dc410380a2013c13a40898b9e17542e38b4a80b3135427c4005805a001404485690aca158c32085d306120c0ca1d810303aa5264a4b953300be01742d1833f0efa320c550892d00b2332a081c0890ba61904016830310361abc35d4089800a041c638802d000a02240428107020601f40b2869312861a142cf85b501223244874416592fa0d140f24107805a022404290b9043a0c2403e8343020e44c407580612679041e0168089043a0c2404290b9068a01f41a19131267a08244a140858112001401686bb067242e44ee80852795040e05c834513b9036e03180610b49021602f804b00b6021405c86d70be9031619c857c81130014036802d0d0a022492480b928e2526464880c500fa040c26c81a707c253cc14480db0b95040e324834529c9036e0e9834121210316016800501125264a3885fb01723244530804d00da1aec19c922701ae20a43558fc281130014093802d0d0a4d9403f82ef0a02059403e86b500120224a6394bf292e54cc3be85f7014201742da943f03ae06bc26c81a70d220fb443094f30a5a0a240688487020e58a42328103007612dc36b93e7121220cc8bb83230fd61fc439386dd0ee21b8c36486ed0392036c0d48319032e3a147d2818b0a76031406382e68353065c0ae40db944e1a1c06d805903522f820e4c1cd096a400a0d7c165005a001404494c700fa525c02d804b00be17dc3be95330d6a1a54106862d0c6245d41bc839b003a1c12044c165005a002435a807d0d0e0014342936505de089c10e85f9011252dc26c81a70d2244cca7980e30a5a0a24068847d090e58a4913802b03da167c1918343048e02840e9806506f2041c0d7819701b506a629b904481b702c40848e851f660c8401280db0e6d02260b2802d0d6a01f4002806d0c9218cc9138343011203448af8525027502262fc802d043a091c77486490c6218b4002806d0d0a06a40e48089040a08344da849a840b01b492c8c65003e006c668807b11550726a1f93310b6a224a0d7c1cd00061b620d4cbdd08060f7a0b2c005005a1aec19c86ab02ca52fc37a949682cb489c5d680d700f6447202cc1531d7614dc75f4005800a190402c802d0ba60c2206ac0d505820afc6a88ec9028e3b7a06ac0bf058a36547c281471e9100160028059005a035408c80e505120d1418240d5800a432402c802d01aa15f437d84d081ab0164002891f005a1a1428083390d760d0c03e80090d260ff451389090fde1bfc3ca88df01aa104403b805b01d5035620f802d00b2432407483b501d600742eb806326360de44cc83f5032e1d940e6800318e626245ce8aa0800b016401680d5221a49240b2833921720c14144923506ee169c2d2879f0009059606a924900b200b48868345060a0a2491a86bb00fa10b207bc5bf048a21ec88a81d281ab01643ea40cd858a3e2205fcee71aae051c76740bba8c2320203dc07b09c204ea02cc05909b200b405f80bb221a01f489983790012064c280869312121fbc3f887950d920334afa841f0a7a073400185af11bd033626c84f68177016426c94f3005a02fc35a80ba817f51ec02c40bb80fa14b4b14859f287e03f202cc0bb06964ff4924802d00b20ff403e81d700120d2446683450c3e1404379856d12121fb43c1816506320b0c57c94e912a901669fe9249005a0d14a0588cd0d761aac06a81cf0d4e0d24066861f02ca1b540f38059035203dc05f8423082e14ac43488230bae0f1c144830281ef049c07b85290a564b420d4c0590daa44340c9850107fe02fc211852b08120fcc4a289cd046a28020b2d029202e3ab46d88e371fd6249c1168255125d03de36a9249221a064c280841f10860ffc29e849b0a521e243c389450f0644fca1589d081ab489c122887b222a4cf2066c6bb068a4434a2a934a817f3adc0ab8dbe817750fc395408ba97a26ea017c0f702ca1e2c772402d805e00b404587ad01d5022e017826b005a02fc0458343219203a400a82c8811750fc016c02f069600b4294802d005e022c05d897d019a) (q (ReplayFast.packedGroup 6 0xd044b8896908d64b0a0fcd573266e018c1ba40db820a13f42a1884f059e516c06d81f9092e442c07dc05b1221036e09a84dd09b6516c07d849701b6442c02d933101f903eea2d836106e644043ef87170ebe03ec1bb8bc1181e2bdc9708a9486ef0ddc596927f12090dde5758be91516104c48880ef04420b6c30786d7048e395a1b9c04928b60a043ac8669056a0ac498e81fd067e49f42ca42cf819203a4aaf93370502016c02991e7263a0b3a1b2c33527ed0d7e096812b16ad0d06176823a861b30442888c2c85e32dc418989c285db0c7c4d842b3866a278a01cd1010fbe1e0c3f087950bbe2d4c52587bd2b6e530401c81f3084a0aca175c0ef22be3bca110d1010fbe1e0c33b86010442292a174c60316d61a32164c65304a90b0e87b8a388567043c36942ab8a262a7a145cc0d172a314a13bc0cb25cd051e0f8814683bb07742c142758a26236a12ac6010b01042e13a8e1d02e205b46f74105820a042c2a180c904aa09a213ad2371f9909a62f393650ffe3d1c7ea8fb3029e2c1a12ad33700b6479c167424d8de6536a085c1050a86042a0d4c1a90e35042e07e810b1285091e55880e117c906ae0b881aa846b1a5c5474159840a0b3a085d44f2662016c88582ce821307e461b825502160c8c19f851522322bd45498c610fda09c4084872102b107e661b910103761f6483d8b4513aa27820dfc18502e63bb2082c4fd020a150c0df80c9088e126424b8667074216948578061266d06fe35b81be83e3176c0b3816d1d9906fe02481050a8613f407481bf03e2032c0449573046a04e20f8c04901d2000434188450e5a07c431b93410556018c030805b263616940fc857500a507e6024860f0d0601da0a3cf612b92051c6d941bf80920004341884f05020dbc12684db266e1374322931b0cd215d42c3882e81d303a4a1f844f1225046e1aa811b16321cfc76740bf86aa2c6439f8173017d036e24a84970cce036c88541058d6e012427e81050a32111c34181bf04d20ba40fc824704ea018c175959b2636169415682b101a215d424185892cf509d68858499092e16340a1881c848f01240008447108a1f5427586bd048d06fe27e81050a3209d40df81f9132227a4159828b0e360bf40b98fa883f3111c427874d026a502c26e8276837f09d419181bf13220f6c0fc91010fbe1f6438b90c5052a48f45388b3f25c22b2a0dfc4fd020a1464427874d05fe0d9426e82c30a3212e41e19153037e20f2161c64d0d7a167a14acb6516e509d627e81050a32111c13a833b05662eb417e8a2309720a520d4c173030e06a2159c7d5289e08fa14ac6032646097c1a693cf23bd09d627e8519088e213c3a6813509ba0a5428c874d109e0bfc1b284b90786454c13a4295a81609de010835f0742211c8ef90d9069909d641e859f037f5a4c2d281bf0361093642784db09ba09da082c52f0a861adc082826903de457c13a824c84ef01243a681350eb2502c01086690b1a0d7a13ad331298e48cc2da41ef83de1f52134c33f04931f3c19d41058492041412a41a98352384a12ad15f175a093638d82fd030a05cc7728e5502ae353a082c249067e0d0c082833b064613f426e826904aa09d4623824d047631da13ac27509f9095627e84dd04d2248c04f871b0c0630dc88b87ef0f2a145413a8277128a185c12a8c7684d34cc413494c68517513c10287f684eb1374134933123ce16fc20c4269828616d43079114849b1a343f087df0f2a1e0c12687c5130627144c985671341095628a8255145a09844cf42558d1a58143f086510dfe28ac4ce8a91173a10aa126ca2114ae4344517424989fa1f54a2781f1878a244c20c88b5089a173c0f8424782861732120c173163108fe11f824102fe05cc0c38df6848308fc2548f4502f6388211fc23f04822a5c79c424182ce05c46ff423f89523ee211dcc532aca2faa11ac073116a07c2103c2412a8d07bea2781ef0bcd07c61198c3483df03e4a1a80fa83bf10bc3ab41d5824e10e20e3c52f03bd069606985a88237059c3c8410d84f21672081c50b24a502ee328888a808f011c424406f85021d4a032c52f03e101262b285630b3e3484145806500920134025819c80cb012414580650206010c01f86350c7e127c261846d034a234a032c049001a01942a78049046a01ae26c919a80cb012401e811a809301241a5810c8093019440d810d0b8251a4145804906c215a40359249251d01ae32085d3021a0194145806f103602ec08c9469068a0c0c35a81c7069201ac31a8d231a02014c079824c834b333c665410da8d208ec05d406b817601bc2e8863f0585019605d828b00ca04648c380bb00ca0754037828b0ba218fc32085630ad2069427d84eb2492233445e81d10692014a032c1d500d602ec037828b009200a41b086350ba218fc2e986410c76158c2e085650ad218bca348249040e50e494790ed00ca07bc97e810d0192126411f91b11a460e3c58486c30e820a5420e838105e20aca103c1d50ba617041249469017601bc14586350b9219046658d01040e1ac419c833f12da014c97a8cce840f0a2c35d41d5851602ec320862f0c7e01bc31a942108de13e205dc0bb069602ec037828b040e206c123946903aa339c68082751a46190440d81d5056a0d2435a8c83038e14344a4424790365264a348d011936) (ReplayFast.packedGroup 6 0x453c5e8915309a62ee2024c049039a000c3088ae117720b6c5e1851123821d94134898907b6088216dc1cd067214a4001881f044308845e84049839a000c57081cd00060ce445b86650ff61ad45ea8aa10d0e01248f29262809307340018aa100920b6c40f94c117a10f6e19c881f039a000c5708687177203bc27c8005063e069478741c5879e2e4435c81c4879f0f3c5c983d18d6e07121e7c1bb159d0d66034855a838b2e240cb83cf172207145c38507171e4fcc5bb41c597120f3c5c883db14ea0c740e2897906b21f843ec86a120f643141e88b2507be2e4ca718ace87bf0f3c5c88a75063a0ce45c78049103e2e34329860104aa2e9c42c43d184e6084c50541c594ea0f445c983df164a29d41e78b9124c61f6486281c5159d0f7e19c91eb244d0f461e78b9107a2498c3ec907b22b22b3a1edcb89079e2e441ed897907be2e4c1e89081164a488421f8323159e2e2c32e85e525390f7e1e78b91159e48bc6768b2487b7280c1e784f517210f462868b88879f2e240cb86b5172614343018b8f27fe2dda0d0c43b0a0a06821c7c77b0d921db4a15853b02c245ca120c55504810bc6141838e835306a417843c98cb64654287844108e50f1e10f8b5e8017241c005416382c63a0c6e6817d1cc1058e1e38dd902c639b21e3c17102ce372a1e1c12b025a2d621d8c54100d10e8e24984150c1e342a1d0c0990f690d5606e87ce84831534034411b86aa090408d439b878e0e1401042b3866e0aca1c7c1c100a50e0610785cf0bae4534a51437793c6148451b43738716485c22584150b8a016c03b435992f2426453a4311826609cc188868b000e1f642dd92a8868330ec599433d8a26325a186c27301c2510a08ac11522160c12034c6b900d10bf6ab98018828f048c4b2408585fa051c38d40698aa201a2024c049010902f602480bc85db0124aeb408980920222167c04909090b2602483a28587012463a418980920622155c0492cf5090e0248242852b0124458429380920cf2145c049052509fe0248448823b012408e427d809252a20a0c049028109a6024914284970124a59424780921d6211dc049267d07e6024936682bb01249b5413f80924da203bc04900ed041602486f6817f01242ec40a980921912034c6b7015202fc09f810500d213b40978c2502ba1fbc35082c316010576614865122320cd4580413f8152041403480bf025e144c3018a650d360ec43f78be717c62ba41e88a1e820b02fc2768069015209d488087d920f604bc09f8b45017706ec4f140af825a26ba054c0a9017e01a41ed8c5309da30b40968beb09da30b45908657015e2adc1388c67049502be5908a59025e07e462882bb138d02a605f806909da44043f0879501522f3461585df11f223d41e6852f025e309c3008b53149656dc30b84af015d02a605f80a900d102be0f984ad010502a6880812d015213b48d3812f020a1f6485d952d076e16cc2d685bb254610ec86287e10f2a1a841e6815d017608ec0578ab1079e0e0a11dcb73079e2ad20aec7e30dca1f7c3af87e10f2a1a848c483cd188e057411d80af1562091c96a862b02be0d8462f8c4484771f8c37287df0ebe1f848c48ab5120a18ac96a815f18920d8462f40bb80921f6485d952d076e16cc2d692a308761f843ca86a1079a450c11d80af01762ac43818b1a84772ad4482831d130105764e280af1381041609791010fb242ec09680a92a5a0edc2db85b30b5a4a8c21d90c50fc21e54350870b0fbe13b41e6815d020a0c7c14a845b015f2d4c16495b70c2e02bca0b410589da04f42a191010fb2431411d84770b3e0cec11f826926ca0324082423b85da25d483e893e82bb1e0c0fc815d047602ec3e087c513de294c3138a4a8477295c58f8e99189d07e60248281228600ac91092790f9e0d0c07185be82bb27144e08c8f149502a61e6852f118623145f485df22021f843ef87950f0604bc5f2860116a6292ca6095b70c2e0e6408781f5010501a605f852f09da01a4054815d17962fcc61485152d0e59343f6415d825a180c1458b950ca20ec45df40a984ea0aac0dd851515d901a68d3823b00d22f345fa96ad185501a609691010fbe1f643c190bb1192303c03480a90cd901a688087d9217604b44648c0f00d202a632b8af680d304b488087d9217623246078bc1095a54b41dc83b70b6e10ec47188e703f21f8c37287e10f2a1a843ef83cd0f820b3c09e8b4d062e01a413f827d02e61afc79f815d0eaa02a2167c049181e28bc3e289a12286183c6058af684b7098412d42aba2021f6483d968713aa2fc211dc23b185a30443308b2084eb04b415541f9825a4a8c4648bc083df1f8cb2740bf8d6e02fa0d4c317063e25c200cc019003e0f242d04147830a1a92084c1a905f9041619d810510de029634c80a4820b0cec11a886e817f150c05f810509fa051ca2d84151226513c227920d00c603ee07387d4817f041405f854328b613f4427813503f2042424b80fb01e9042627e884f09b60d840f7837309fa213c27e84dd28b6104c488860f00ba423c08441f9859e13f20f7cc5317d6304493f87630fa6434206dc275061902fe08280db0a8602fc27e8147213607ba0a3d45b2ae60dd402f8910817f032427e945b03f2179c074849706b2513c42280bf06460cfc092814723aa0c7c18b8c7b0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x15542a6822283bf0eac0ef4233897a14d2006c00d05f1086e006821a841f00341074223801a0d620f9c00d078d078e006839a835f003417e4069801a01a200cc00d0031069e00686fc80ab003402a41a3801a0a1a0cfc00d12f501be006806e82eb00340cf4129801a04a2087c00d109d03ee006847681cf00341e540c5801a2132061c00d109502f600688408163003441e408d801a030a035c00d061501460068836809f003441a404d801a20c2025c00d105d010e006882880830034410403f801a1682010c00d004100f6000829309f100ce11e8fbe8053177c87f87df0f061f843ca86a10ac218045258b530ca656dca6080290866185c08783af29961ea437c824f0346078a014c60104aa4f8430b401184f20bd2007c00d077643a405f8387078d0036026804b0086003c006803d007e0c540ce808d0022129409d80c4802301340258315033a00f401f8029006600440358ca0806700a404683150466012c0278403044609a41364029811a1a14119804d0096013c02880e728be261464885fb017a0144026804b009e039c4c2808d28be17eca7d83cd062a06741198033001e003401e803f002202840d39475075a15f4456839f24f201043b98391067e039477481f300520d3c058856b06d901ae035823281cf0c54025804d033a003c07d8315009608cc026819d001e466c26c80e70e550236026804b062a0674007800d027205d404680fa82eb003c0068139009a012c18a819d007a00fc0d7857c808301340258315033a00f401f81750082052415141af84661abc18a804d00a21aec002833f0aba14b40d784c508ae0ac205ec40301790c561198543062a003c006803d007e0e8409d83888743146c11943158a9608ce18a823315aa0134025803d007e06742f381af08fa52dc38d431584662b54021804b001a0e8404681af0ab21c6a119cad5008600f401f800f001a0c5411984a5027615642f34233801a012c0218315074202343cd8ad5007a52ec01f8479092e11a44748513119608cc46a882b035e0cdc2ac859709de307c470446980860c5456a8479007e11a42a98bff20c211c4793446988f2010c01e803f02162c9c234846b02e237aa18ac043007e11e424b831509021454285890a8903234c28688e888fb00fc01e8a8c88f3012c021800d08f20e840268051098911e60258043007a01442ab87aa88e7060476d446f82da3852020c041007a00fc0ba8ec902d237e20bac041007a00fc0ba446d8c0628c20bacedf1c1a05d479843f982020fe222bc043007e18e44e74453ad0e114632882e08893451429644318bba283a1d6c043007a00fc2f441218cbe048217cc0d705f204e2101c2030a464af41d6863d0c1e016c1d8892508250ec631e8631257a4c6c44783bb0be60f82101d2bd228a080c333860f2b72473c25d92bb0862104c43585c50a4607f4318857e8437000442080a8817f17ec10d80be862b00f40218ad50f4a088a17ac213062a216c17a424b82e2374a120c5070dbd083e2a283b0835b06b454c820f0a2604b48ae87eb227e4a8c544420f956a083c3bd87e30d6a092a107c1ad1532083c536833928aa2a4409688c8841f083c55982410b210b8e28287790fde2fec2654241841e2acc42a81ad153204cc19789331511083e18b81ad1532083c09981ad15320734343868d0d761f6485d90c5285621d4548832328a9083e0d68a990d6e1cf455a41ad951209040e68197035a11243c28efd0a7a2a441078ab3084646a453d420f841e090434386ba841f06b422487d9041e092e8808ab2841f09040e68a89035a11243c28efd1522065c29e82e310c506b612081cd0d0606b442b850d0a162ad454883c5213e184484d94550cca092c05f882f0646083c536813916b608ec3488ab288931ba43c68ab5155a09043438449089b2e8c3c34449839a065c0028a891dfa14ec54884a1088e19940678499024e03b40c583232c59090635c8ab322021f648a8878d0a2a45f442b850d039a090484e43d587aa30f221cc17f02f23c321abc4cd06ae114a21ac12b061e3d82219c1fb0c3110b61a28f36846b08d4052442b865e0cac50844258166505220ed145257a0a0c8fa440f9e2205847d841638bce03240b144099e8a3d840a981551cda35c406493650bcd07e691a92ed0cca07e207ac113019203d414282b087f307d41628c1687e3034491a427789b209da1f5c60517ee5a421f0c60f228a02fc8a088fa87b704c4312887d0c4218a43bd912f0b7616cc34743298652197443e877b225e16ec2d9873510f107660ec81e1228a31321e7c511079d0ea6289818a859305a40c18f8a85870ea40e6420785860b2410343a98006088216dc3a9267108861108bd70d6a01265ea822117ae0b6c0248b3485d310fc03e4221942e0cdc1108bc3025a1b1c5dc85130c160b6c59a94f922ce1fbc3508ae12c5211e2110ca17066e0b6c59a85af05d22f5411087eb22c6498c541868b24460f6a174c2e90bee13c41f583df800a2022174c2e90a2a2ee484f915309fe2f4432c8a1707be2d14631898885d3285c19b92af0fde1fac3ca916305d22f541ef87c513110f7e50b82db166a08742fc8ae1046623045e842e996f60b6c59a848105d2488c54183db863e2f3c21f898885b70bbc53c82db042a285a16dc6b517aa2b842d78c928443) (ReplayFast.packedGroup 6 0x25e263804917d617943428a8b007217ec10e91f10fc21a848748a2115562f9201cc097098e00e45c280e101da260c56c8c15165e01245da40ed8072025c2af812d170a10ec2638a110c0a03b45978273061e10ac10a8c1d2b7a565c186847f0e261c1c0b8843d04ba0b1c56d40ed809208745c280e1176a13f418e83b51d5900e604b8039087644143cc876306d24b5201cc097098e04b401c8beb00922cfc09e830f121e3d7a01cc12d063a0d742f58437088214042838bc117ae03b45f288c300722fa2076c24f279d02be0b88e36812f29f404b8a8b015e1de444440af95161d4435c873b156d025e545809714fa10ec8e440979516031c0d640498d72025c2ee800902ea01241618505015e54248b787ef23121e542b795d9186102be004817500920b0c04b85dd015e17dc076898f143a2dbc13087ef0f2a30c2076c3cd0a0a17742af86030cf2194444290030bda1fbc3f58b47094e12cc258836123121a843ca913f086615bc30b8c31083e10a41b5825501da0ebc1db83f503fe1d0c45488eb117503b63d484cb0452110c40281fe815f0b0c1598110812f05d402486b9012e0b8c088409782ea002402486b905861ad4076807d05d2025c02482c30a0a54248b787ef0e1653e41408201143a263c57385e304c20844199846d294602bc267409785865424a7c82810402025a057c09305e9025e024850522de1fc437686c90fd644fc3f787950d42180c0cb812d015e1b0453b853d0e4a18a425984b1083e10a41d783b91e960ea40c680370126025c13481dd12aa0be457241ddad221f144c64097904a284c4ef80972c521b6c50d81dd0da103b6282860317b622143f787eb0fe21a8489f86c90dda065c09680af0d8229dc29e8437088a1284258842901da0ea419b8a1881db2eec45c80ed122e2f645a383f92b5d0b8e00482c30567180c21183b3119e0b8a0bac1750d7223c20bac00902ea0bf4289845282eb05d400486030cf21ad437881ad05661a6c3f787eb0f2a44fc1ac843b0b624a8c3e1826f024e0c244f5821d0f8a25821acc1750012180c35a86f105661a6c3f781ad0a5e28dc19b82a1134e08741da8005032e038475a83451d050ace004865d15fe002432e86f3186e29bc946893282eb002415981750d6a1bc42e1890882eb002435a82b30de224243f6876b0fde1a8457f8a3721ee040c6118bf102ea0cfc15980090d6a1bc448487ef0d4228dc57f90f718461fb43b5810317e20a0452e805285670024228865122322fbc159435585aa0d521a7c39507a90bf600482b312961ae4063804885f70d3c17e89f905f6142c4fa434f85fa27e44fd834f05f61b044fa434f85fa27e44fd82fb13ea1e243c182f286170bec4fa89fb05fa27e425389cb0a16065c18587db13f90c2e18582fd13f20bec4fa89cb18721fb43af92f113e50bf617d86b913fa27d417e834198322752185c6b513fd0bee1a089ff05f60c2a1a0c34105f61ae44fe434193f627e44f984ab0ce2252a17dc9fb0bbe0bec4fc89f321fe1f7c3c183411a2a27fa1a0c9fb13e60bec25f83158706080e30686810cce14ac1c582030a46112c1d8837285f727cc4fd82fd0bbe43fc3ec907b05f6506a17ec6b713fd0bee4ed83230ce60bf44fb82fb062a0e0cb5287b30fbe223488089f113fa13c485f431585fa27dc33983231a090c2e35a89fc85fb19cc19186b718e6031ca2a89f50a0659343bb8789242a232217dc9f913b60c8c33986b30a3a27f440f88d08573197433c85b105721e3a17cc5610cf208443e285e30f661ec43d792ad0f4e41ec264869a829b04dc0584087829a3ec2028c08700a10a4e070843b025a220c73683230192511408d42879e72053473d426d8476217a110c26d12cd04461108b2302222e1435a8b830bbe28046788acc844304445c282210c960f42110c465050e2e0c2ef829304422e0434f865527d90a4e08886b717090a1e08886b5170904465008acd050e2c8c0888b80850f0a1c1408acd0cba45543f787ed0f2a1f144bb843f16fa17741478b80850f29cc56692ff170109b64aa8111131d096e56f80c3179628542ef804919e22cca061c6b5179a0d04024c293000209b435c80c3009213dc32440c385262f2450a826d15be0a1c5e6833328361fbc3509691178e030c3ca870b0d720a04a7c82010c16261c38482110bc6098412d941d0c36024c27b82f5883e0eec134426d850e2f3450a8adf06662f245e58c1b04da1fac4c39163250d0a1e1498a150d2e0ce49178fcf00120a1c56f898708aa2f2c9598bc685270a4c17a800917950bd6540831d0d0e0a4c5e68339142a2b7c19886b708410a4e50a8bc915024bfc56f40c3942a0a04000926d24f2030c19c8adf176e2f3430582fb0fde1e543e28986850f0a0400086850672198c86e926d02ea08ec1ad42698c1e112420c404995be0a1c1498bcb00922a0427c831d05ea09a45e642f5867240cc1988a14809348bc0248bcc85272f241748bc5001208742fd8335257d0a1e35c826d0d6e2f32136cbcb15be09b4540831d066a21b2136cbcb15be488419194da80931a5c5e59279244210fc1918bc506de0f745e3804903fa1122134c2690fb241ec562822084d31a345e54049844213e456f8335032e14341e9400380060122127c51f04070e2c10140b7816e01da11ec5430aa2)) (q (ReplayFast.packedGroup 6 0x3b14211889a84e71ae41468005039a1ad4159819704e62dcc2868809165650fc59d842301c23ae46518e8284e71ae40e686b50566065c093828d000a0c3c139835905ee50fc4828eae86b30734286850b181e427c2788bb3287e24142118e7919463aa2159c6b9051a001435a8ba1051a00140e68293086a2cec5958b731146426c5a442938a1a142c5ae4269827a08040d686970de23d841878b3b05262d5210ccabf15821414565410b84d22c54085895d0566080c0858269162a1ad458984a10e89042e4f3810b04d22c54357850116221ad4589821905662c14a2a852915e22bec32a84a721fe0e3c3f1410b84d22c5435a8b130cee2c441598b0510e621dc08585070a162bec57891530c2200a4587410b96220acc582810b09562b8a085c10b04d22c54159820306b1042e1348b1516220acc5828af1094e042c5618339103e0d662cf9070821709a458a8b1105662c1457884a70d6a0864589887310ee0cacb20905314c60d0c19f8345034a409407f90311f9a042c794826504c605843678f73084e20b483242b384d21adc58a4269856609a458942b39622180c35c8b050a1a065c9ff8ae284d344043ec907b13ce312c588424f8716093cb14849726c6088a12bce5f02d2375a10dc2571c4e094471741c1880a10020d7c247035e086a0ded3bf0a360f1427685f3273210bc1fb9365291d03ae0758185030e05fc6ed40b19c12060c76c405785660dd2021c21d0382035c05c821d26b6010c03081bd14c2035ca38806d0172087402b9133001a2aba02bcb51016245b2021c0d7017208749ad947100da0d14a059221244e4cf431986430512010c88a802106e20ef4a09858900ad07061a2830681ef017407b40d7848a035c1ac87cf061a0874134863906060c242df887b0382032c1b083fd068a0d9a1b0c073105a0d8401087b908250d9e35d823d01922a321b0c073105a0e1401042fd85fa0f3c5cd426984d2035e06b835d843a0ed2134d279048e1a14000823b01ae0c341fe86bb10f649e412281c1016209a491040b18e9a02c426d94fe84d304ec03980c9047a0d1454640d78b7e0d7418683fd068a42e491386bb06b624e406b855904d21efa1aec30d07fa1cac1adc23d0d750d6610e877f048a0a9419f83028653479c416805f07190c362df833906190c4609d807315190c36b1292268347502c5544145a13e068a001c0030399021e2048163028a021a185c0cb03d6203a17ec515038900de01b872880d701ac12342f985f2144c28a899485f326ac28889a085eb1954253838e85d30dfc1e442e3a012407c1298e42812f025c64442ab902e0aaa13ec119137d0536208827c808301040a642cf8a0a0f6a165c505065107e634081f880b3083c02c42c7841e51ea056c20f1315011e056804685670eec1f9429f866e27b418e856c85230cbc19b830a850f0a1c18b870e850f254c18f8ac8842f0fc410b4269a44e42e4a01800c84ab0cdc1988b1e845352644ee4217860a0a2491a40c181820df20eec17503ba055c104cdb91a5a060c6ab41a780021a0c0ae81a6840304b40958b5482ef06247888f6102ee40d20c4c4391eb2061476640bd830a061c6f2400f8bf6003a026c0bd043606240264119a6ca247c1a281190402247c05994151ed2039435b82348233046448f41ef8ab60b3c20940b7880e02da08cc3450402032408c81ef029e05dc81941199ab6053c78740e581660464936948501c908061008b17140a053c6a342019cd635bc06e807f02ae2c5a0f7cd5b1ade05dc6db41e9841215e4a56925683bb3ad472d81831ba905d681a8f0d030638d20afc15f02ea05b40b88d5726ca379a0bac87f26ca36e20afcfb91dce35f40c193651c29052603f868882670324a36857c81db209c075c0eb02fa05e46f340eb9bfe060c7674097850e05240a98e6680df25f4064891480cb4d943ea40399e1a0d0c77f402da2ca01ba003c09700ca00b4003843b00720f342ee80eb112222545ba89ff16e624f430280e106ce0b2c42c8a7f04ca098c255957681d7025c016806501d6314c4828a5726f60c744e2821d0bfe0ed4479823d1d5903ae21d855f0cf61f244f7867b0abe10ec3e48b210c0a19ec2af843b0f92177491193230eea1da43f087df04ca098c8c487950ebe1c5c3c182910c2e246444094670e4e0c7431180eb08b219ac14f40eb94fe07a433a4065805a001c04b80390ad6131c0708009078604f403284f31cd63ddc98d80ea80cb2dcc21d89a916c500b60038a710d0a025c01c84c713b200b45538049156e01944a885fb043a299c8748c2f156101965f692870a221f8454a86a1025e2ac487b8a66805b025c2638c6b0ef61f8c8808049156d001e00380970b5600b403280e10ae217fc10b4065805a025c09986b9154e141c0cb8065035900b600385ab012e0bbc263813d026605d4076823d1ebd001e04b82ef098e04f4016817501da264401c85fb026610ec0038ab7120609cc0ee86e10eb6057c0ad845d00fe064c25080692add077685d90c52b2657a2003c5dd02661a2c00387d90b76431444c8a0a82eb0bbc4c88c6b0bfe1dec0f7890281db2a9c62085dd062100b609982ef012e1ae4479802d0a0e065c7b0830f00ca2ad204bca8b012e2cfc1878aeb17fa1cbc3c194e917d1025e5458097098e01245f58c151325) (q (ReplayFast.packedGroup 6 0x1ad41e680530846029c05180ab011e223ca648009148e370c253941d1809002604b8227000e0f340408423014e02ac04794c90012427c09e909f0d6a00241e18d6e811f36fc7f88091011e017400b941d03a102ae02980070846025c04080a7044e14bc35a83cd001202ac447893509ee0b6c07081c71b5e0c4c59f8b4d2c9a1d3c3d9879c81c3108c2f7909b0a4a454c09380e1167e1b2c1c140e181020c4c1098daf1b6608e42998700815703840038423012e020411386b5079a00240558dad1b3a0c4c45740e1800e108c04b8081044e14bc35a83cd0012014c1a5954711fa23646d68fc9062636f40638b3e814f001c21180970102089c29786b5079a002402980a7015603846d68d9d06260d2c59f88fd11b2031c7e48dbc81c3001c04082270d6a0f340048053111e0b6c5d58d9f1b32031c1898b3e814f06cc0038423012e08ac05340aba5de531ca6488670edd029e00380970102089c29783cd032e029c97794c91f55029e3758ca31af5028e2f088970fce16cc16c4097800e0f3404b80a30bf20d8c9a284230bc214bc35a800900a613dc05380ab2bba2bac51083eb22a62f92055c0ab17be2bac30e95710b9e087c00e8a2110a60fac5f240ab8d962ce430e95710b9e087c00e885308b5029e00383cd012e028c21185e10d6a002402981c7014e02ac0708123169a59343d982b705f5038657b964d13de1ecc15b40ab8a5e2f7c30e923324ea173c2eb945b074e288430285390a024c0c43540a788461784aee8bc105e61f443ca81b90c2d028e35a800900a625d40a38992812f014c00480070d6a025c6108007053a04ac0cb84230a5e1ad4029830f014614fc06381c704b6454c5f28a210e9209ea051c30f02561e1c84a86e32bf2056c0708a20812f108c2978b3f14e2031c07081970a7e06543c4400f89260e7425240078d6a00244f486b9000e003c02980a3000e003c05382c3012e131c0048053283a03ec002813d022e141c09184351515029e04b82c3098e0024053899302620c4c09e9513032e10b47ac40a780a6048c263811681472f7c091810a812f028c04b88a48147030c5ef84f12839003e0048b2f001e025c5ac400f80121ae45b18053036e2cfa003c009001e1ad459786b90012025c5ac867b00a62d8c0038b3f018e10ecae880aa800f001c5ac400f8d6a003c00489e880fb065c34e400f812e003c03e8007000251cc16180530146029a055d107150a21943e5826f03661d74ad082b4814f04c400385dd0cfa157c462899315d6084c18982790cae1e4c398872f0e6646243c187c10dca52842b7866f0cda110c1cb81b3036a0b5416f82ad03fe03740cc400f812e01f400385dd00a619fc09880a715d6195c51087b723021cbc5f2828f050a183c31c800e814f01f4003800128e6014c051c123022d025e2ae86b907bd01f6452825a80a71ad4053833b014e0d0c19f83450646028c093807d035a025c2ae86b9039a065c000800905021f3c28683d700a603243f881fd0d921bb40c5818d015613649a2820d13462174506826112fd02ae0498fa301563e2c162825313d5029e051807d035a025c2ae86b9039a065c35a867f014e002414090a30c06143437985cb0d26136497b8fb9083e0bb424940a7839a55cc05385010a1a142c5b98bb3181e2fa42238523163e0b7419389c52ae231241bd859f06d2413a053d573024e07340538b731766108c85887870dc604044e293452ae246d45f48c4906f60da4192904c82030c4c83a40a7839a065c0538b2b141a0af456b40a3814604ac35a86b9039a025c149807d035a15740cb81010646071400492790c060f5c97b87ef08461e544bf87c5141907165b98467165504069368b731656029e30184230f9a4bda051c6b50d72073403e81ad032e029c05183430201028e03e81ad0d721ad405381cd032e028c19f8101a4da0c9479c40a3814e1ae40e681971e6601f40d680970aba1ad479b82931e6a0d34191810124f2028c3e74101814e3292051c0c910ce3b1c6b08101045e028c4bf89c50c16108c97b40a78d6a1ae40e68097052601f40d6855d032e0d1493681d7221a52c40e680a7084604445d98b2b0a4a0cbc91481c4814f0c947b240a3814e08bc13340978d72073435a8049040204f4378809708120d141928f6a812f01f40d6826908ea17dc024813d04021ae40e681970d6a19fc296846504e63cdc1598f3f084e025c9b2814d1ac257d46348f47045e4334122896112e2269c16589c4812f04f40e6819704023cfc05180c9064a0cec04b40a39bee3b1c2be833f06863cd4799810103f60b9c39383e5014635841f68f3a85670f343788197083e0f8c1f483ff080a14f479d87d51e7a37dc3c3878501920dac89f907b18f64a8c0c083d9185509ce35a86b904d214b403e81ad009204f41008345221a492433f83bb0bee0004159827307c21692159c5a704e70c947b642698d720734024813d0402065c27b941d1e86443492485a71eed075e0e68409068a4434a588f6b1ede108c5d9832f165501f635c81cd0d6a0a34002807d0092080409e86f11ec20c3c1348b7280fb1ae4146800504e6002403e810f101250fc1468005039a065c28682f706964924a3882b30086075c23142f78e364cc42da8fd485670a3400281cd0696443492483492962010c2d381d712fe) (ReplayFast.packedGroup 6 0x8f42a5915f019225f2063c0110026037c1088501044e242437987ef0dfe1c2c22f80c706961eb407c809300a608f41a189ba818f0984009850100a608f42a589a300fe08dc18f8319038e06b407781a5018d037e52b834103890046106801101be0a84398420d8022098410686b70bc6515414e820118ae2a743f0429d82ce58b4944800524da4b44123401193d6004417d81c5041a51540098003143908860029288802327ac19382ef00210836191833906861adc1a281cd002209841108201063e0832110c261062608360cb8f8e802307144f5801105f5082629487471491060e10a860903c21c7c0c1825c8027004c14e81cc802728ac10682090fb243140098b4920f62dbc60781670442091c519833900d64b44936422182ce14bc0029156841308841048b4884430834110926303590886110820c8567059c51942ad847a56a214fc16722ad0a76515820d0d6e303c19b94db15e508869119287180210fc4ce4209ac9e08320d9c5bd2a661caa0b3c6b70586059c104822082cf06cc0b384a709462b9a110c1670a1618e433286a70d52414c182925d1e5205ac0c08fcd27fa3932104c66512b906ce35383390c7208840b38665060a49740d9834b06924924a4c93fd0a1608220d9c50b032e0baa0b3c6650c72059c0d986b7132e088619c92268367059c33186650d6e2bbc0e68bf9057628920b3c1670cc6199431c8339244e06cc014899b29a224da0d9c1670cc6199494387e10f2a06cc3e28a28836706cc0b392870fc21e542978665097e1f1450941b382ce4a1c3f086a10cc619945798c0721ee28aa0b3c6650c720ce491381670cc606cc110820d0576086a149cf2510263c82003cfc9000d036e17e80da845f060c2374209a816079c1499035203e24ac104822f00510a4e149829d1e223c1477d8f0b045e0afc014429d830238bc7198e39045e0b0401442939aba0604698428f827a059406587ce850f03244dd402d850200b2024c1f1081e3d82003c0070091036e00380da850b001c1ad427f800e28f2038c00700e109ee003828684e7001c1af426f800e0a7a01ec0070079076600381d88353001c0d4426d800e1c7202cc00700b109a6003899084cf001c4b9425b800e311a126c00709c90906003896c847f001c36a4239800e0b1a056c007015908c6003849c845b001c1e0409b800e026a067c007019d08ae003891c844b001c4904221800e2bd210fc0071471086e0038a2c8433001c4e14213800e2ec2106c007181908060038b7083ff001c27c41e5800e30a20edc00716ad075e00389ec83ab001c59041cb800e31320e3c007163907160038a548373001c62941b7800e290a0dac00714b106ce0038c088343001c54d4199800e253a0cac00709fd059e003899e82c3001c27d400991ba05840b3800882c335740b08d70832725f4136872a82f305e40b9817f1e6d05e67d381671eb1056e11f936503ca046a0a3c23f10be0422001c007028e040c00141478bbe051c0e590ff0fbe1d7c3c196452b0254dc1aa89d8828f093452b4103a2021f7c3b5810280071adc0014131a2be200c4894123847a3dd208bc1691365044670f83891c120324636410182320e22014c0070222259401489570682258a014c02912b6030c080411180521adc4ad4029800e258c08b81110cee1fe43fe86110a5604048a9895f00522582080c10112b1045e4b2850d000e25944b1819712aa275c4b04111800e255c4b1850b12c211343604101800e258c2ef9207020225944b08651168a24c2080c0071262258c35b895b12c20404088833912a50446003896322021f8c283945505ea255a026c04d0222366c1158d8a822308c41178fdc809b3f94809822d1b55001e35c8006803f007c00b804c820f07cc90f4101848203ee3ec910080fb04b403e401b800a065c7d840158036005411d803e81c30d2c02140c79e0a083c78140c3847a427a055c8150a962272053c31710b6004a051c21b05c5025e0ea80ed08e6382a048c17902fa37c2018d15f0192034488580310e55023e40185e680a7001c35d404984fe026a003c0970092001c34b8053011e2724286819701224b4c3f886c90222031c29d4091866a0cbc55c408f811e00144048053000e01243e381970a1a023c002813d0c062ca4048825b025a3dac1a2833c8093014c003865105860124211850d216242948b74049800e014c047804905860014404860316520442047c053000e023c02480012c1a025c2848111018e252a04bc2c3000e014c2868096811f014c00382c3011e15740518453000e143416140a382220b0c28682c3012f108c9c09686811f001c1618053011e025c063894b01460ddc0ed8333157d028e19186510a0a068415c81930862042a04bc053000e0b0c32880c301222fbc16787ef05f62aec59b86a121ee17744a5872307061074083408f80a6001c16180010ca219fc2f8941d09ee03ec04786030442030c2828bef0bc61fbc3858091059e0bec55d821104c22d0c22f846d0706024c20f83bb07c22044598810705d10246112937106662aea047c053000e0b0c3288697011e145c048860b065a0ccc10c82e10d35024617d83770626141416b8bee811f001c04782fb059e0dda047c053000e19441709608800f1ae4003400982da3532003c2c3000e025c04082270a5e)))) (q (q (ReplayFast.packedGroup 6 0x5bc1288dde8137026c0b392890afa08e44dd409b8d6e059c94486ab0162059c29492e701b2091c0024091830a08ba00ac6830029011e2df829a808b0114023408d868a03f203bc4ed037a077a028c07700a238e40b7903480ef3e9c70981871f61003e308800e80eb068ca07405182e65992010c299140e05441254019811a082a00bc019022606740598345002e024482a8e4f02f63dd200cc3450031007e08c8a6a8033005c08c8050802f09fc0ff810f013618c431e8637052a06541df801500320d2c00b80b9003e05dc1338349034d005e13f81ff021e026c318863d0c6e057414a8195077e005400c8643221a0d2c08f82b1002e347403a801f83e6122a00bc09b0c8618c431e863702ba047c158827f052a07fc0ca83bf002e005400c910d00ee00842fd801e80ef0fbc083813f0829007e1df8019221a0d2c1fa8379003e00860878074802f043c31e86370c620a54321834b01664d9400b811f00420ac42df807584ce05da00bc10f0c7a02cc31b8631052a492408f84250c8617ec2f98099002e07441578267007f0d140bb40218c7a01da004d36500921f54003c0c9021a042c08d8343004204349b2810b047a002401f8121000d00fe133823f0672065c06f80f080134d9443d85bf032a122c05f803e800f008411e8195021a4d94085833f004208f40038125019201d41208197001203c40a785311e7e0f9c05b4075a6ca21ec178848b007f01d401f81fe8243043c0ff4021821a4d9448f893900e6032c01081390276068c0908fc90ab60ce40a24121821a4d94416891e821b1094a0885550231042ea0c91e681e74d94142872a81bf143412d40cd80e603ec06680f301be0b0a07dc073019609dc14f813880ab0154a4e81ae81e7001426c805481bf20b416640cda6aa479a05ac0cd09a202d41a6815b01e64d9406b940b0636037c07d8463154a0aa438d40fb805203ec081c335066224fa079c16725110336066936502b652f48f3834d00be037c07980fb9b7205547dc40f3846a207c8ef8fd502d605546ae40df9e2240d40b58fb0819b345c0ad40c780e60344a0581e322bd027e2be91b51375007e2df801e813b027c202809c8163059c358926d000902be48082a31929024e7d080cd1de102460488e0902fe3902048c18702fa3da2028cb0d012202c201ec03d1e86387c0be8fd0807b1eec56840398bf648740288020803f07cc4634013832a139a008c039002606ec0088093003e00e401e801300a6097c06381ad04e20c7493187df0fb20a1439086e901be010c06b90471f5e4d9405740c78022007c01e8013087e4884624833f074a1f5a009c03d012600e41988011003e087434281b927ee1fbc3f886a10d9243dc0e58013039a143442e83510425004e00f801101f649e4093828d0072024c198803d03724fdc3f886ed0fda1dac390865d044a08ac13282630c0a097c06380f30206147c06f80130c5203bc377847b0fba06441c9825311da0b42081c0d726ca0a1407c40fb8072024c198803d03724fdc3f886ed0fda1c84008801f04be06b41388053018e037c06b936501e608f407cc08700622a32079c5130a2a0794061801281bf0cc4280851f041e004c07786c504a606440c7812704f9031e2a58042807b007c01e80108073007c0498011007200f635b922f0672059c1104039838e00e458f827515fe00f40d69279087e04d4085802d0c9e550cb04403d863a014cb0280c3186d007e049801f064a00f406381c70b0a2c7a063c12b042a181408687e90e9606e43f2964e807b08045b994db158d007e00f80fb003e1adc0e68093014e2b1c01e801302062cea01ec0c70126007c0538ac70d6e07340cb803d03c20c5201ec6650ece2b1c101852b0fe617f41c18f89024200f41bf8780818f024c00f80a7158e1adc0e68197035a0014138831d24c61f7c3ec87210dd2031c009866528aa080c3f9833f070607840798f8303fa0a62063c33101de142c4a686c4803f1a040498605002208040e38215065604ac13c810d0e621cbc399870b0e421bb406386b7039a065c06f80130cca007c0ec82030a561fcc0f6825d03960b2432f82d281bf03bc285818a818f080435b81ad061e04ac0e38093042a043439986ed0d921cc4385832b0d0200440e68005032e1844063885d031a062c109825301de0eec05f80132c5207b480240c78656142c283801303ca454c0e5865f0305024e0e2801104be024c06f86b7245e0ce40e68005035a42e4186819724c60c740938b96812727ac0e28ced05f50046008898f002208642ef893b21fe1f6483d8093039a1adc4e283650051024e10c85df114225c487f87e30d921f6483d8b6f1dfa2714325801280731bcc12a8a568023004401c80f904c2031c04982850291024e12a82110c0a09842f1831f038e06e48aa87ef0e161e5474c845f04b2186c0e5809303b2107c3078493002610640f283af18a90526029834506863e3c4d680312141031e00880f904aa098401c8227029205e414280c682f3181413085e3044e0c7c0d48319038e06b48aa8fcf0fde1c2c3ca910f0701052600880f904aa06e418f82852065031e80990350696031c0bc40f98022037e52b81c5037627aa063d013029252fc6d54039802200e428f80528073004400980df04c2031c0dc8b1f063e0cc407780530072) (q (ReplayFast.packedGroup 6 0x13041114037a97a006a018cf1502da3ed2016c337066a075a00bc13d002d00ae1078008803700ac00d4025835e001a004c02d00620024012823d023100c600b802d0062085c0034031802e0d2407a402d868a005e004801700d201ba00bc0170012153401e4017802e0324004823d1229005e00b93651139005e11e8009801207fc0168017019222749b2803c805b002400b81ff1229002600483c509d6111c4014009802e179c3418008805700fc0488de702e23b9a012c0eb012d006e024887e80230044280806b004a006c1a180d700564d94029823d151a457c06187a08057006c00885010686035c9b2802500d6058c06e80b700a5006e00d802580221404070401ba17201ac0088501003630fc8f380510006014c11e8025066200aa012d0b90022006c61f91e7012200c478c401180360094002851f041e00441a1826b0696134492e89ba8057002c137831d03a90096008806b06860d2c05a8285150d0046041801b0022010c06b9365004a01a407c4025810e500411e8a348023006c28f804d22be00e4107821d0a9615242a380650e5601b400886d700564cc49ad8289005a0a92008c01b2ada0044050806b044e0d3419182ef006e54f462181fb00e2185403c8e811f963bc4012829707325314438873701de0c849618a9480e33adc0a98fc480cb006c1ae404d8a3e083c10e830901a6152c0804039841e4d9401c8b9f217100e603980390a3653e201cc01b26ca03dc04c402d838604a200dc01b24f204d4016863700d6026a00dc21d1f9e0d0c0358281087e49e4899802b068a1f3c3eb80cb01c604ec01c887b01ae16fc03980ad00a6152420b88f71165002e2b68a6706622762003c007068a001c03e80070696006c005826700ca4ff40264065800e006cab98aa9027a205c57e80d1040a111c0f980e7018a023411e9248809b002c003834b003655cc554813d04da01349248231001e09a428681e70145003e40f9455001d0136003800b0036233409e86b700ee01c4a3881dc808f05d405e8f11030238e2005c00700360fc400d813d000e55cc005881f28aa4ff4007400b800e0d2400d834b001608f49248aa9102e08d4466903502ea4d940598047039e013406089490a1a2542005c13d078a138c85f844f198a08d40ba4007800e006cab9813d011e0194a2a881f001652f4007400b8036001c047808500ca1adc1188197103e51541a6848d0c0e202c136807515ba002c0ab815e80170944005936508c1019600d8007027a01fc1a6848d00ca026e0298285213901fe00d8007011e0214a5e8071287e051c08480d100fe057a047c0070162006c09e84d9011e214414880a4811f001c00d813d09b2032c6628286810b01446628d1726ca032c042408d8b7e026c12240219aaa05a469540078042001a03cc15304ad008600d813d09be136484e8004800f0d0c00d813d102e001c10293650fee099c54684dd296e25bc12186ad0509001e0038343003655cc554813d102e02bc046872b0e36137411e802118f215dc0478079001a0504354805280431cac11e833f0686091413380210586065c41c89410332029c49740af800e0d0c00d8aa9102e331403980cb0e560cfc11e80f30d5208ec04c85770286091410182670199023e2df8245118e50b2046c01b1552432487287f700c2099cb25830a800f0d0c00d8aa9102e023c133800702b216fc122887b011a439404480610137231c0e94007811e006c40b9365000e0232047c01b011e33149b280cb01f9023e00d87f7219208140464065827a205c318863709b6064a024c40b148100fe0488173030e377200dc03f015e019402490c90036023c04d9365035502ee51f8110815f140400d408f807e1f5401f90c900ca07c400dc03f00ca006c8648049015e4d94047891e803700fc032897d047a006c161408f847a001201fc34500fa019401f8f61206a05dc0bd90c9011e38e201fc065007e05f40c383451eb100fe03e80650176044c01f40bb80ca02ec6fe80b326ca0d140ce8189047a432458b40bb80ca05fc1a281891c6a43249b28b78811f4d940a5407d8a960012032c08f00ca02fc05d86b70462001403e40bb8676023c03280bb017e09a42898409019e08c4107891f12fa4d944e940cf832e01c479c408f811e001400b408f8d6e066c1a582670a96033c06c8b51011d036643d808e819f09a405d80bf0a26048a05fc0bf1806068205fc31d061e076a05dc12b025a09cc18e8a68811f08f4273406580ca146c002406581d202ec12680cf00ca023a05dc0e9016f08f44be409b83e22c0c86480648053040c014408380d6014a001c0830006026c28681b6813744043ec907b0a1a0d944f240038006020c28980c30176087a041c06b0006026c29781b514ae177c41f883b144244043f087df0f2a1e0c05b83cd025e294c3008b53149656dca6084ad095e07d40418616816f01ac0da80030136030c51d8a211866284204dca57036a29142838a3b22a6294c25f8a20800701ac04d80030369026e28a809b0435000e035809b13de28bc0018a20813714540dd89e080270f14009406b8672026c1a3806b02ce4a24058c6b7000901ae19c8167056649b4035828e8137026c19c86b7053e1aac05883490d6e50443e7800481370ce40b3928901361a141a6828b0c660452005c00b02d6) (ReplayFast.packedGroup 5 0x1147dd40198f2e0d5c00c813d26ca331406589bd09b21e8a00cc1bf0061005619f80548027107c009852926a2006400a852926a200641df806b149255cc0398007001a000486e8328803314a403586830cca426c2238073004900562948637002a136c004401380d6107c30885290026124a00ac52905861fcc1194013878a001c0ca80130002138c66286370029002e1a280038106006411e800b0a3e457c001834b0115000e00580190a3e457c11e800323ce152c4dd40038006066c1a68851091a032c01c8164803308f400580190052006c06493490446004400181b28053006401c823d0016000c035868500e60044366855b26924d9404c86fb016a00041408fcf0b9e175c9ac81ef01b60be4040815e8033002c9fe819b00160fc401c80030692004411481dd051e2332005c00b0056002c0148009003200b40728100805b14049b280aa8053002c02080c900064bb42de40198016000c076854b0af9002e936800a8007000c041400b800a0022001c003009600249fe834b00720c8c03583490086002a001c04b00720c8c0048003044620b400d80d10051000e191804b001200b401b834d0646012c00d8009006e0064a0580b5281e05cc0c280031dbe0944405402d80964d240044029809204ea00cc3230032012c0358349068e00440ad802923c6006a014c32302b600e405a882d02e60614001860f049e031c770826105f100660258039064601ac008801903361344004800b851e00b4181932f01a2011c0148319001500b6008803906460a2410b802d009a00fa00cc3230022012c1a687ad0e2a015c032863900320c1c028803680cb004438a87ad0646012c18283030032199c96680368033175c2e780190b25015e191834d28160252028d1e322161eb41a6404b847a152c035851f00a2457c02b936500962e649734057864626ea028c1190175013612d8275128d0126036807300360324084402d805a0122025c03900a501260da833103a9010628f8008807b0c04044401d803a032c2a4803d003a083c02080c91751010600e820f0a3e00e489980e307f60e9c02b401d841e1cac0368549003a04ec03d885f05fe0c040089497112616d40a185f30252012c8ba81e90b1606c200ec33f0e5601b440b801d1126067c00383010022525c2da90cb028500fe023803da5ce00e635b82ad0a360a14a7f909d0c8600e401e94110692068c1588041000d00f601c851b050a53fc15680c3007a088c1d184c123cd00f6416915f003500e628d8285055a427431b8683068a00e408e80c9044620b45464039868a0cfc14280c3055a146c1248007026e04c4546882d0132))) (q (ReplayFast.packedGroup 4 0x360c08b8d2e801b00846bd400980120002005c00501920004001851f000a3f24111823d03822a32002c001000a000e2a58345000600aa002c00b000200a40058005000208f400894970e55002e05b8000800b00040cd8001047a00143954009800600a2002c001047a02e44be805f00ba016c03380b922160014000823d151a001e000800300220bfc00e8806800b00a4000c001068a0012000c05300d6001c0008005001207e4104801e801301acab9813d001214a400740098016001c03980b3084a003408f82b0800b014c0048005000200b4340806b236a1aac35386af00261f549b2820700360a2c1a64013a36a1a0400080c900b200bc00d80a926ca0a0c1538b7f069a053420280950f2e0354009827b0bf60582004c083001200b400c8053002a1a040038001002e1ab4354823b05560f9c0ca401980a6004c09e4015802a0064161401780a6005400b9573001d00660cb85730192081447e401580a600b44168d1700e61a04003801701f6136c0098015003100b6018802d0e56032c064805300d604f46628529151900b6018881726ca014c03581eb040a00b43538a8c80630024029891f12fa1abc9b281328037027c00d40259f42024c0e48024803f07fc00f402d800e00040c9402b801200a601c813c804b00ec17286cf0e4e) (q (ReplayFast.packedGroup 3 0xc0038005000208f40648100800f0014000823d0196002c8af8003000e00e418840078002000c297800b102e457c00280cb047a15242a38007134a0024007803d06860cfc00e94f3027a4b9c04e89a3116603fc00891f5006a004c3eb81f721ca018c03085a5009e08b4013800d069e00cc1cc932508360a4c0b488e4802700040058007001e53cc2a4823d000600241a188b3027a47d4008854722be0cfc07f809d000a032c97389a5102e43341a98c790aea0a34082840d0026008ca9e81550049004e000800b000e003c11e8003000a032c973915f0019001e0008003000a032c003885e801f00e4000400d801a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35220 : (runProg 6 (evenMask 217) (s35220,get4 s35220 0) p35220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h56 h58 h64 h78 h79 h87 h91 h94 h96 h103 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35220 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4142,(R Z7588 u94 94),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R (R Z5248 u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2010 103),(R Z5804 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6924,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4367 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1268 121),(R Z5374 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6110,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4662 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R Z5486 u91 91),Z1487,Z1487⟩,⟨Z2401,(R (R Z6562 u52 52) u94 94),Z2401,Z2401⟩,⟨Z3533,Z7229,Z3533,Z3533⟩⟩,⟨⟨(R u15 Z722 15),Z5136,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1787 u39 39),(R (R Z5669 u106 106) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2634 u52 52),Z6788,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3754,Z7412,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u87 87),(R Z7674 u46 46),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z5276 u87 87) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2042 56),Z5827,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2921 57),Z6943,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4509,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1312 u58 58),Z5398,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z7123,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4723 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1522 u32 32),(R Z5508 u91 91),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2433,(R (R Z6694 u46 46) u52 52),Z2433,Z2433⟩,⟨Z3575,(R Z7268 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z819 1),Z5164,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1854 68),(R Z5690 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6825 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3787,(R Z7440 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4252 u87 87),(R (R Z7759 u46 46) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R Z5295 u87 87) u124 124),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z5852,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z7005 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4584 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,(R Z5424 u91 91),Z1347,Z1347⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6310 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3321,(R Z7167 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R Z650 u78 78),Z5074,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1640 96),Z5551,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2481,Z6739,Z2481,Z2481⟩,⟨Z3642,Z7302,Z3642,Z3642⟩⟩,⟨⟨Z895,Z5186,Z895,Z895⟩,⟨(R u117 Z1907 117),(R Z5760 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6871,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3837,(R Z7464 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4322 u91 91),(R Z7823 u46 46),(R u68 Z171 68)⟩,⟨(R u56 Z1186 56),(R Z5320 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5982,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3015 57),Z7053,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4616,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1409,(R (R Z5466 u91 91) u106 106),Z1409,Z1409⟩,⟨Z2336,(R Z6453 u94 94),Z2336,Z2336⟩,⟨Z3451,Z7190,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5099 u91 91) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6764,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3712,(R Z7359 u94 94),Z3712,Z3712⟩⟩,⟨⟨Z935,(R (R Z5213 u87 87) u91 91),Z935,Z935⟩,⟨Z1959,(R (R Z5780 u106 106) u124 124),Z1959,Z1959⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6905,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3877,(R Z7510 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,Z7602,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z5252 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2014 103),Z5809,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2819 53),(R Z6928 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z270,Z4395,Z270,Z270⟩,⟨(R u121 Z1280 121),(R (R Z5379 u106 106) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6129 u94 94),Z2228,Z2228⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z7086,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4670,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1498 u94 94),(R (R Z5491 u91 91) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2407,(R Z6594 u52 52),Z2407,Z2407⟩,⟨Z3539,Z7243,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z726 15),(R Z5150 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1805,Z5673,Z1805,Z1805⟩,⟨Z2645,(R Z6796 u94 94),Z2645,Z2645⟩,⟨Z3760,(R Z7419 u46 46),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4218 u87 87),(R (R Z7693 u46 46) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1077,(R Z5280 u87 87),Z1077,Z1077⟩,⟨(R u56 Z2050 56),(R Z5835 u124 124),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2928 57),Z6973,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4555 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R Z5405 u124 124),Z1328,Z1328⟩,⟨Z2252,(R Z6226 u52 52),Z2252,Z2252⟩,⟨(R u128 Z3244 128),(R Z7131 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4730,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1566,Z5527,Z1566,Z1566⟩,⟨(R u103 Z2441 103),Z6719,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3586,Z7284,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z845 65),Z5170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),Z5697,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6830,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3805,(R Z7445 u94 94),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4282,(R (R (R Z7764 u46 46) u52 52) u94 94),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),(R (R Z5300 u87 87) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5861 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),(R Z7012 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4590,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z5429 u91 91),Z1355,Z1355⟩,⟨Z2306,(R Z6334 u46 46),Z2306,Z2306⟩,⟨Z3337,Z7175,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z655 14),Z5081,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5556 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2488 128),Z6745,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3651,Z7323,Z3651,Z3651⟩⟩,⟨⟨Z903,(R (R Z5193 u87 87) u91 91),Z903,Z903⟩,⟨(R u117 Z1914 117),(R (R Z5765 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),(R (R Z6879 u46 46) u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3858,(R Z7477 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4338 u91 91),(R Z7837 u46 46),(R u1 Z193 1)⟩,⟨(R u96 Z1219 96),Z5332,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨(R (R Z3050 u91 91) u124 124),Z7062,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4620,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R (R Z5471 u91 91) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2346,(R Z6493 u94 94),Z2346,Z2346⟩,⟨Z3460,Z7194,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z710 15),Z5106,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6770,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3718,(R Z7366 u46 46),Z3718,Z3718⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5217 u87 87) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,(R (R Z5787 u106 106) u124 124),Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6909,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3881,(R Z7526 u94 94),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4182,(R Z7641 u52 52),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z5257 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2023 103),Z5816,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6935,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4417,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1290,(R Z5387 u124 124),Z1290,Z1290⟩,⟨Z2234,Z6146,Z2234,Z2234⟩,⟨(R u128 Z3196 128),Z7095,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4690,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R (R Z5496 u91 91) u124 124),Z1507,Z1507⟩,⟨(R u15 Z2414 15),Z6642,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3550,(R Z7254 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z731 15),(R Z5155 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1825 4),Z5678,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,Z6803,Z2660,Z2660⟩,⟨Z3775,Z7425,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4230 u87 87),Z7724,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R Z5285 u87 87),Z1093,Z1093⟩,⟨(R u103 Z2061 103),(R Z5840 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2933 121),Z6983,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4559 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1337 u94 94),Z5411,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2259,Z6270,Z2259,Z2259⟩,⟨Z3263,(R (R Z7135 u52 52) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5058 u87 87) u91 91),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u15 Z1570 15),(R Z5542 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2459,Z6728,Z2459,Z2459⟩,⟨Z3594,Z7294,Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z5175 u124 124),Z859,Z859⟩,⟨(R u53 Z1877 53),(R Z5705 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2726 53),(R (R Z6844 u46 46) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3827,(R Z7450 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4301 u124 124),(R Z7787 u46 46),(R u68 Z163 68)⟩,⟨Z1134,(R Z5305 u87 87),Z1134,Z1134⟩,⟨(R Z2131 u106 106),Z5868,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7032 u46 46) u52 52),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4595,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1366,(R Z5446 u91 91),Z1366,Z1366⟩,⟨(R Z2320 u46 46),(R Z6362 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z663 14),Z5087,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u1 Z1668 1),Z5560,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u128 Z2494 128),Z6751,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3675,(R Z7339 u46 46),Z3675,Z3675⟩⟩,⟨⟨Z913,(R Z5200 u87 87),Z913,Z913⟩,⟨Z1928,(R Z5769 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z6889,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3862,(R Z7483 u46 46),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4344 u91 91),(R Z7846 u52 52),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),Z5339,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z6014 u46 46),Z2207,Z2207⟩,⟨(R (R Z3075 u58 58) u64 64),Z7068,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z517,Z4642,Z517,Z517⟩,⟨Z1450,(R Z5475 u91 91),Z1450,Z1450⟩,⟨Z2382,Z6515,Z2382,Z2382⟩,⟨Z3488,(R Z7198 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z714 15),(R Z5112 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1744,(R Z5584 u124 124),Z1744,Z1744⟩,⟨(R Z2585 u58 58),Z6776,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3729,(R Z7388 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z973 4),(R Z5223 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,(R Z5793 u124 124),Z1971,Z1971⟩,⟨(R u117 Z2784 117),(R Z6913 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3885,(R Z7553 u46 46),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4194 u87 87) u91 91),(R Z7649 u94 94),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R (R Z5271 u87 87) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2027 103),Z5821,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),Z6939,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4480,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R Z5394 u124 124),Z1302,Z1302⟩,⟨Z2238,(R Z6154 u46 46),Z2238,Z2238⟩,⟨Z3230,Z7109,Z3230,Z3230⟩⟩,⟨⟨(R u68 Z583 68),Z4707,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1517 14),(R Z5501 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2428,(R Z6673 u46 46),Z2428,Z2428⟩,⟨Z3568,(R Z7261 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u14 Z773 14),Z5159,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1836 4),Z5685,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,(R Z6819 u94 94),Z2665,Z2665⟩,⟨Z3782,Z7431,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4248 u87 87),(R (R Z7744 u46 46) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R Z5290 u87 87),Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z5845,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),(R Z6998 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4565 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1342,(R Z5419 u91 91),Z1342,Z1342⟩,⟨Z2273,(R Z6286 u52 52),Z2273,Z2273⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7160,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5066 u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1583 96),(R Z5546 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6735,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩,⟨⟨Z885,(R Z5180 u124 124),Z885,Z885⟩,⟨(R u53 Z1891 53),(R Z5754 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),Z6853,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3831,Z7458,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4306,(R Z7794 u52 52),(R u68 Z167 68)⟩,⟨Z1151,(R Z5312 u87 87),Z1151,Z1151⟩,⟨Z2151,Z5966,Z2151,Z2151⟩,⟨(R u57 Z3010 57),(R Z7043 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4612 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1397,(R Z5452 u91 91),Z1397,Z1397⟩,⟨Z2325,(R Z6410 u94 94),Z2325,Z2325⟩,⟨Z3373,(R Z7184 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z5094 u91 91),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u65 Z1694 65),Z5565,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2500 128),Z6759,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3696,(R Z7353 u94 94),Z3696,Z3696⟩⟩,⟨⟨Z917,(R Z5207 u87 87),Z917,Z917⟩,⟨(R Z1948 u46 46),(R Z5774 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2752 117),Z6898,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3873,Z7501,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4358 u91 91) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),Z5358,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,(R Z6062 u94 94),Z2214,Z2214⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7072 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4647,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1471,(R Z5481 u91 91),Z1471,Z1471⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6549 u94 94),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z718 15),Z5129,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1762 u106 106),(R Z5664 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6782,Z2602,Z2602⟩,⟨Z3738,(R Z7395 u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z984 4),(R Z5228 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z5797,Z1975,Z1975⟩,⟨(R u117 Z2788 117),Z6919,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z4129 u91 91),Z7575,(R Z4129 u91 91),(R Z4129 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4150 u106 106),(R (R Z7593 u46 46) u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z5249 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2011 103),Z5805,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6925,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z251,(R Z4368 u91 91),Z251,Z251⟩,⟨(R u121 Z1270 121),(R Z5375 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6114,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7079,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4663 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1495 u94 94),(R Z5487 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2402,Z6581,Z2402,Z2402⟩,⟨Z3534,(R Z7234 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z723 15),Z5137,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1796 103),(R Z5670 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2635 u52 52),(R Z6789 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,(R Z7413 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4208 u87 87),(R Z7678 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5277 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u56 Z2044 56),(R Z5829 u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2922 57),(R Z6944 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u58 58),(R Z5400 u124 124),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2243,Z6213,Z2243,Z2243⟩,⟨(R Z3236 u64 64),(R Z7124 u46 46),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4726 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,(R Z5522 u106 106),Z1553,Z1553⟩,⟨(R u103 Z2435 103),(R Z6702 u52 52),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3577,(R Z7274 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z823 1),Z5165,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1857 68),Z5691,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),Z6826,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3789,Z7441,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4254 u91 91),(R Z7760 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R Z5296 u87 87),Z1121,Z1121⟩,⟨(R u57 Z2100 57),Z5855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),Z7006,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4585 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1348,(R Z5425 u91 91),Z1348,Z1348⟩,⟨(R Z2293 u124 124),Z6322,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3325,(R (R Z7168 u46 46) u52 52),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u79 79),(R Z5078 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5552,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2483 128),Z6740,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3644,(R Z7303 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z897,(R Z5190 u124 124),Z897,Z897⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5761 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2739 117),(R Z6874 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3839,Z7468,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4329 u91 91) u106 106),(R Z7833 u46 46),(R u68 Z172 68)⟩,⟨(R u56 Z1189 56),(R Z5321 u91 91),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5986,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3036 121),Z7057,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z464,Z4617,Z464,Z464⟩,⟨Z1410,(R (R Z5467 u91 91) u106 106),Z1410,Z1410⟩,⟨Z2342,Z6470,Z2342,Z2342⟩,⟨Z3452,Z7191,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z707 15),(R Z5100 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1717,Z5571,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6767,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3713,(R (R Z7360 u52 52) u94 94),Z3713,Z3713⟩⟩,⟨⟨Z938,(R (R Z5214 u87 87) u91 91),Z938,Z938⟩,⟨Z1961,(R Z5781 u106 106),Z1961,Z1961⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6906,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3878,Z7513,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R Z7623 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5253 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2018 103),Z5810,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2821 53),Z6929,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4398,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1282 u91 91),(R Z5381 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2230,(R Z6130 u94 94),Z2230,Z2230⟩,⟨(R (R Z3180 u58 58) u64 64),Z7087,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4672,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R Z5492 u91 91),Z1499,Z1499⟩,⟨(R u15 Z2408 15),Z6609,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3540,Z7245,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z728 15),(R Z5151 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 Z1808 103),Z5674,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2646,Z6797,Z2646,Z2646⟩,⟨Z3761,Z7420,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4220 u87 87),(R (R Z7695 u52 52) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z5282 u87 87) u124 124),Z1087,Z1087⟩,⟨(R Z2052 u39 39),(R Z5836 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u57 Z2929 57) u58 58),Z6976,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4556 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,Z5407,Z1330,Z1330⟩,⟨Z2254,Z6234,Z2254,Z2254⟩,⟨(R u128 Z3245 128),(R Z7132 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4731,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1567 15),(R Z5529 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u103 Z2444 103),(R Z6721 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3589,(R Z7287 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),Z5171,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),(R Z5699 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z6839 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3806,(R Z7447 u94 94),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4286,(R (R Z7766 u52 52) u94 94),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),(R Z5301 u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z5862,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R Z7023 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4592,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5430 u91 91),Z1358,Z1358⟩,⟨(R Z2316 u46 46),(R Z6342 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z657 14),Z5082,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5557,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2490 128),(R Z6746 u52 52),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3671,Z7332,Z3671,Z3671⟩⟩,⟨⟨Z905,(R Z5194 u87 87),Z905,Z905⟩,⟨(R u117 Z1917 117),(R Z5766 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6885,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3859,(R Z7479 u46 46),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4341 u91 91),(R (R Z7838 u46 46) u52 52),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),Z5333,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,Z6009,Z2196,Z2196⟩,⟨Z3062,(R Z7064 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4624,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,(R Z6494 u94 94),Z2347,Z2347⟩,⟨Z3463,Z7195,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z711 15),Z5107,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1734,(R Z5578 u124 124),Z1734,Z1734⟩,⟨Z2560,Z6773,Z2560,Z2560⟩,⟨Z3719,Z7367,Z3719,Z3719⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R Z5219 u87 87) u91 91) u124 124),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1966,(R Z5788 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6910,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3882,(R (R Z7527 u46 46) u94 94),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4186,(R Z7643 u94 94),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z5268 u87 87) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2024 103),Z5817,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2869 56),(R Z6936 u94 94),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z281,Z4418,Z281,Z281⟩,⟨Z1291,Z5388,Z1291,Z1291⟩,⟨Z2235,Z6149,Z2235,Z2235⟩,⟨(R u128 Z3198 128),(R Z7097 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4692,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1508 14),(R Z5497 u91 91),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2417 15),(R Z6646 u52 52),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3563,(R (R Z7255 u52 52) u94 94),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z5156 u106 106),Z758,Z758⟩,⟨(R u4 Z1827 4),Z5679,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,(R Z6808 u94 94),Z2661,Z2661⟩,⟨Z3776,Z7428,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4242 u87 87) u124 124),(R (R Z7737 u46 46) u94 94),Z88⟩,⟨Z1098,(R Z5286 u87 87),Z1098,Z1098⟩,⟨(R u103 Z2065 103),Z5841,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2934 121),Z6989,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4560 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R Z5415 u124 124),Z1338,Z1338⟩,⟨Z2261,Z6273,Z2261,Z2261⟩,⟨(R u128 Z3293 128),(R Z7141 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5059 u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1571,(R Z5543 u106 106),Z1571,Z1571⟩,⟨Z2461,Z6732,Z2461,Z2461⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩,⟨⟨Z864,Z5176,Z864,Z864⟩,⟨(R u53 Z1879 53),(R Z5706 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),(R Z6845 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3828,(R (R Z7451 u52 52) u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4302 u124 124),Z7788,(R u68 Z164 68)⟩,⟨Z1135,(R Z5306 u87 87),Z1135,Z1135⟩,⟨Z2138,(R Z5872 u124 124),Z2138,Z2138⟩,⟨(R u57 Z3001 57),(R Z7034 u52 52),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4596,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,(R Z5447 u91 91),Z1367,Z1367⟩,⟨Z2321,(R Z6394 u52 52),Z2321,Z2321⟩,⟨Z3355,Z7181,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z664 14),(R Z5088 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u1 Z1674 1),Z5561,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,Z6753,Z2495,Z2495⟩,⟨Z3677,(R Z7343 u94 94),Z3677,Z3677⟩⟩,⟨⟨Z914,(R Z5201 u87 87),Z914,Z914⟩,⟨Z1931,(R (R Z5771 u106 106) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z6891 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3863,(R (R Z7484 u46 46) u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4345 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5353 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z6022 u52 52),Z2210,Z2210⟩,⟨(R (R Z3076 u52 52) u58 58),Z7069,(R (R Z3076 u52 52) u58 58),(R (R Z3076 u52 52) u58 58)⟩⟩,⟨⟨Z523,Z4644,Z523,Z523⟩,⟨Z1452,(R (R Z5478 u91 91) u124 124),Z1452,Z1452⟩,⟨Z2388,(R Z6526 u52 52),Z2388,Z2388⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z715 15),Z5113,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1750,(R Z5585 u124 124),Z1750,Z1750⟩,⟨Z2598,(R Z6777 u52 52),Z2598,Z2598⟩,⟨Z3733,Z7389,Z3733,Z3733⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5225 u87 87) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,Z5794,Z1972,Z1972⟩,⟨(R u117 Z2785 117),Z6914,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3886,Z7554,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4195 u87 87) u91 91),(R (R Z7650 u52 52) u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R (R Z5272 u87 87) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2028 103),Z5822,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6940,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z334,Z4488,Z334,Z334⟩,⟨Z1305,Z5395,Z1305,Z1305⟩,⟨Z2239,(R Z6162 u52 52),Z2239,Z2239⟩,⟨(R Z3232 u64 64),(R Z7114 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4708,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1518,(R Z5502 u91 91),Z1518,Z1518⟩,⟨(R u103 Z2429 103),Z6677,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3570,Z7262,Z3570,Z3570⟩⟩,⟨⟨(R u96 Z804 96),Z5160,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1848 68),Z5686,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2695,Z6820,Z2695,Z2695⟩,⟨Z3783,(R Z7434 u94 94),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4249 u87 87),(R Z7754 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R Z5291 u87 87),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),(R (R Z6999 u52 52) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4571 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,(R (R Z5421 u91 91) u106 106),Z1343,Z1343⟩,⟨Z2275,Z6298,Z2275,Z2275⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7161 u52 52),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5070 u87 87) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5548 u106 106) u124 124),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6736,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩,⟨⟨Z888,Z5181,Z888,Z888⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5755 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2735 53),(R Z6859 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3832,Z7461,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4310,(R Z7806 u52 52),(R u68 Z168 68)⟩,⟨Z1153,(R Z5313 u91 91),Z1153,Z1153⟩,⟨(R (R Z2157 u46 46) u58 58),Z5970,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3011 57),Z7044,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4613,Z436,Z436⟩,⟨Z1398,(R Z5453 u91 91),Z1398,Z1398⟩,⟨Z2328,Z6414,Z2328,Z2328⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5095 u91 91),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u65 Z1700 65),Z5566,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,(R Z6760 u46 46),Z2502,Z2502⟩,⟨Z3707,(R Z7356 u94 94),Z3707,Z3707⟩⟩,⟨⟨Z924,(R (R Z5208 u87 87) u91 91),Z924,Z924⟩,⟨(R Z1949 u46 46),(R (R Z5776 u106 106) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2753,Z6901,Z2753,Z2753⟩,⟨Z3874,(R Z7502 u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4360 u91 91) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1250 57),(R Z5360 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7073,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4648,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1472,(R Z5482 u91 91),Z1472,Z1472⟩,⟨(R Z2398 u78 78),(R Z6550 u94 94),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3527,Z7224,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z719 15),Z5131,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1763 u106 106),(R Z5665 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,(R Z6783 u94 94),Z2607,Z2607⟩,⟨Z3739,Z7400,Z3739,Z3739⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5232 u87 87) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,(R Z5799 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z6920,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4130 u91 91),(R Z7576 u52 52),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4151 u106 106),(R Z7594 u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z5250 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2012 103),Z5806,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6926,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z258,(R Z4382 u106 106),Z258,Z258⟩,⟨(R u121 Z1271 121),(R Z5376 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7080 u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4664 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1496 u94 94),(R Z5488 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2404,(R Z6585 u46 46),Z2404,Z2404⟩,⟨Z3536,Z7235,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z724 15),(R Z5148 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z1802 103),(R Z5671 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2639,Z6790,Z2639,Z2639⟩,⟨Z3758,Z7414,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4213 u87 87) u106 106),Z7679,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5278 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u56 Z2046 56),Z5830,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2926 57),(R Z6967 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4511,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,Z5401,Z1316,Z1316⟩,⟨Z2245,Z6214,Z2245,Z2245⟩,⟨Z3237,(R Z7126 u52 52),Z3237,Z3237⟩⟩,⟨⟨Z595,(R Z4728 u124 124),Z595,Z595⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨(R u103 Z2438 103),Z6716,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3583,(R Z7279 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z840 65),Z5166,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z5692,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6827 u52 52),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3801,(R Z7442 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4258,(R (R Z7761 u52 52) u94 94),(R u4 Z156 4)⟩,⟨(R Z1123 u94 94),(R Z5297 u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),Z5856,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),Z7009,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4587 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5426 u91 91),Z1349,Z1349⟩,⟨(R (R Z2294 u106 106) u124 124),Z6329,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3331,(R Z7170 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z653 14),Z5079,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5553,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2484,Z6742,Z2484,Z2484⟩,⟨Z3645,Z7304,Z3645,Z3645⟩⟩,⟨⟨Z899,(R Z5191 u124 124),Z899,Z899⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5762 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2740 117),Z6875,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3840,(R Z7475 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4332 u91 91) u106 106),Z7834,(R u68 Z173 68)⟩,⟨(R u56 Z1192 56),(R (R Z5324 u91 91) u124 124),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2189,(R Z5990 u94 94),Z2189,Z2189⟩,⟨(R u121 Z3037 121),(R Z7058 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4618,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),(R (R Z5468 u91 91) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2344,(R Z6478 u46 46),Z2344,Z2344⟩,⟨Z3456,(R Z7192 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z708 15),(R Z5101 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1724,(R Z5574 u124 124),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6768,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3715,Z7364,Z3715,Z3715⟩⟩,⟨⟨Z947,(R (R Z5215 u87 87) u91 91),Z947,Z947⟩,⟨Z1963,(R Z5782 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z6907 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3879,(R Z7522 u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4166,Z7624,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z5255 u87 87) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2020 103),(R Z5814 u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2843 117),Z6933,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4410 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1288,Z5382,Z1288,Z1288⟩,⟨Z2232,Z6138,Z2232,Z2232⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z7091 u46 46),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4674,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R Z5493 u91 91),Z1505,Z1505⟩,⟨(R u15 Z2411 15),(R Z6622 u52 52),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3547,(R Z7248 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z729 15),(R Z5152 u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨Z2647,Z6798,Z2647,Z2647⟩,⟨Z3762,Z7423,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4222 u87 87),Z7702,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5283 u87 87),Z1088,Z1088⟩,⟨(R u103 Z2057 103),Z5837,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2930 121),(R Z6978 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4557 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1335 u94 94),(R Z5409 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2256,(R Z6254 u94 94),Z2256,Z2256⟩,⟨(R u128 Z3246 128),(R (R Z7133 u46 46) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4732,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1568,Z5530,Z1568,Z1568⟩,⟨(R Z2450 u79 79),Z6722,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3591,(R (R Z7288 u46 46) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),Z5172,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),Z5700,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R Z6842 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3823,(R Z7448 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4288,Z7773,(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),(R Z5302 u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5866 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7028,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4593,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R (R Z5444 u91 91) u106 106),Z1363,Z1363⟩,⟨(R Z2318 u46 46),Z6350,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3351,(R Z7178 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z658 14),(R Z5085 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5558,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u128 Z2492 128),Z6748,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3672,(R Z7333 u94 94),Z3672,Z3672⟩⟩,⟨⟨Z908,(R Z5196 u87 87),Z908,Z908⟩,⟨Z1924,(R Z5767 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z6886,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3860,Z7480,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4342 u91 91),(R Z7843 u46 46),(R u65 Z206 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5337 u124 124),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),Z7065,(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4630,Z493,Z493⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5473 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2376,Z6513,Z2376,Z2376⟩,⟨Z3465,Z7196,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z712 15),Z5108,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨(R (R Z2581 u52 52) u58 58),Z6774,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3722,(R Z7368 u52 52),Z3722,Z3722⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5220 u87 87) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1968,Z5789,Z1968,Z1968⟩,⟨(R u53 Z2762 53),Z6911,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3883,(R Z7528 u94 94),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4188,(R Z7644 u94 94),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5269 u87 87) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2025 103),Z5818,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2875 56),Z6937,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u15 Z289 15),Z4419,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1299,Z5389,Z1299,Z1299⟩,⟨Z2236,Z6150,Z2236,Z2236⟩,⟨(R Z3209 u94 94),Z7098,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z580 68),Z4702,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R Z5498 u91 91),Z1509,Z1509⟩,⟨(R u15 Z2420 15),Z6653,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3564,Z7259,Z3564,Z3564⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5157,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1831 4),Z5682,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z6809,Z2662,Z2662⟩,⟨Z3778,Z7429,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4246 u87 87),(R Z7738 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R Z5287 u87 87),Z1099,Z1099⟩,⟨(R Z2082 u120 120),Z5842,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2936 121),(R Z6992 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4562 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1339 u94 94),(R Z5416 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2264,Z6274,Z2264,Z2264⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7142,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z644,(R (R Z5063 u87 87) u106 106),Z644,Z644⟩,⟨(R u15 Z1572 15),(R Z5544 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2463,Z6733,Z2463,Z2463⟩,⟨Z3596,Z7296,Z3596,Z3596⟩⟩,⟨⟨Z877,Z5177,Z877,Z877⟩,⟨(R u53 Z1881 53),Z5707,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),(R (R Z6846 u52 52) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3829,Z7455,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4303 u124 124),(R Z7791 u46 46),(R u68 Z165 68)⟩,⟨Z1137,(R (R Z5310 u87 87) u124 124),Z1137,Z1137⟩,⟨Z2140,Z5934,Z2140,Z2140⟩,⟨(R u57 Z3002 57),Z7038,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4604,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5449 u91 91),Z1394,Z1394⟩,⟨Z2322,Z6402,Z2322,Z2322⟩,⟨Z3357,Z7182,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z5092 u91 91) u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u65 Z1689 65),(R Z5563 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2496 128),(R Z6754 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3690,(R Z7349 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z915,(R (R Z5205 u87 87) u124 124),Z915,Z915⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6892,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3866,(R Z7486 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4346 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1244 57),Z5354,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),Z7070,(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4645,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1469,(R Z5479 u91 91),Z1469,Z1469⟩,⟨(R Z2395 u106 106),(R Z6542 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3491,(R Z7200 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z716 15),Z5114,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1760 u106 106),Z5586,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2599,Z6780,Z2599,Z2599⟩,⟨Z3735,(R Z7392 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z978 4),(R Z5226 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨(R u117 Z2786 117),(R Z6915 u52 52),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4122 u87 87),(R Z7568 u94 94),(R Z4122 u87 87),(R Z4122 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4198 u87 87),(R Z7656 u46 46),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2029 103),(R Z5825 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),Z6941,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4496,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u58 58),Z5396,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2240,Z6182,Z2240,Z2240⟩,⟨(R Z3233 u64 64),(R Z7118 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4721 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1519 14),(R (R Z5506 u91 91) u124 124),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2430,Z6678,Z2430,Z2430⟩,⟨Z3572,Z7265,Z3572,Z3572⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5162 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),Z5687,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2696,Z6823,Z2696,Z2696⟩,⟨Z3784,Z7438,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4250 u87 87),(R (R Z7755 u46 46) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R Z5292 u87 87),Z1108,Z1108⟩,⟨(R u57 Z2091 57),(R Z5850 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2940 121),Z7003,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4580 u106 106) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1344,(R Z5422 u91 91),Z1344,Z1344⟩,⟨(R (R Z2289 u106 106) u124 124),Z6302,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3317,(R Z7163 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5071 u87 87),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5549 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6737,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3633,Z7300,Z3633,Z3633⟩⟩,⟨⟨Z891,Z5182,Z891,Z891⟩,⟨(R u117 Z1903 117),(R (R Z5758 u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6869,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3833,Z7462,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4312,(R Z7810 u52 52),(R u68 Z169 68)⟩,⟨Z1155,(R (R Z5317 u91 91) u106 106),Z1155,Z1155⟩,⟨(R (R Z2159 u46 46) u58 58),Z5974,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3012 57),Z7048,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨Z1403,(R (R Z5464 u91 91) u106 106),Z1403,Z1403⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,⟨Z3417,(R Z7186 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5096 u91 91),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u65 Z1703 65),Z5567,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3708,(R Z7357 u94 94),Z3708,Z3708⟩⟩,⟨⟨Z926,(R (R Z5210 u87 87) u91 91),Z926,Z926⟩,⟨(R Z1950 u46 46),(R Z5777 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6902,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨Z3875,Z7503,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z225,(R Z4362 u91 91),Z225,Z225⟩,⟨(R u57 Z1253 57),Z5362,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2216,(R Z6094 u52 52),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7076,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4656,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,(R Z5483 u91 91),Z1473,Z1473⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6553 u46 46) u94 94),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3530,(R Z7225 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z720 15),Z5132,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1764 u106 106),(R Z5666 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,Z6784,Z2608,Z2608⟩,⟨Z3741,(R Z7401 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u68 Z999 68),(R Z5233 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2007 103),Z5800,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2805 u120 120),(R Z6922 u94 94),(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨(R Z4131 u91 91),Z7579,(R Z4131 u91 91),(R Z4131 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4161,(R Z7601 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z5251 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2013 103),(R Z5808 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2817 53),Z6927,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z264,Z4393,Z264,Z264⟩,⟨(R u121 Z1279 121),(R Z5377 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6126,Z2226,Z2226⟩,⟨Z3158,(R Z7085 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),Z4666,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1497 u94 94),(R Z5489 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2405 15),Z6590,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3538,Z7239,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z725 15),(R Z5149 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u103 Z1803 103),Z5672,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2644,(R Z6791 u52 52),Z2644,Z2644⟩,⟨Z3759,Z7415,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4214 u87 87) u106 106),(R Z7688 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R Z5279 u87 87),Z1076,Z1076⟩,⟨(R u56 Z2047 56),Z5831,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2927 57),Z6968,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4554 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,Z5402,Z1317,Z1317⟩,⟨Z2248,Z6222,Z2248,Z2248⟩,⟨(R u128 Z3243 128),(R Z7128 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z599,Z4729,Z599,Z599⟩,⟨(R u15 Z1565 15),Z5525,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2439,Z6718,Z2439,Z2439⟩,⟨Z3585,(R Z7283 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z843 65),(R Z5169 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6829 u94 94),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3803,(R Z7444 u94 94),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4278,(R (R Z7763 u46 46) u94 94),(R u4 Z157 4)⟩,⟨(R Z1124 u94 94),(R Z5298 u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5860 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),Z7011,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4588 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1350,(R (R Z5428 u91 91) u124 124),Z1350,Z1350⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨Z3333,Z7173,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z654 14),Z5080,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5554,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2486 128),(R Z6744 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3647,(R Z7305 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z901,Z5192,Z901,Z901⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5763 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2741 117),(R Z6878 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3854,Z7476,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4334 u91 91),(R Z7835 u52 52),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R Z5326 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,Z5993,Z2191,Z2191⟩,⟨(R u121 Z3039 121),Z7059,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4619,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),(R (R (R Z5470 u91 91) u106 106) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,(R Z6486 u52 52),Z2345,Z2345⟩,⟨Z3458,Z7193,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z709 15),(R Z5105 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1726,Z5575,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6769 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3716,Z7365,Z3716,Z3716⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5216 u87 87) u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1964,(R (R Z5786 u106 106) u124 124),Z1964,Z1964⟩,⟨(R u53 Z2759 53),Z6908,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3880,(R Z7525 u94 94),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4178 u124 124),(R Z7633 u94 94),(R u65 Z25 65)⟩,⟨Z1023,(R Z5256 u87 87),Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R Z5815 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6934,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4414,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1289,Z5383,Z1289,Z1289⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨(R (R Z3183 u46 46) u58 58),(R Z7093 u52 52),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4682 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1506 14),(R Z5494 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2413,Z6634,Z2413,Z2413⟩,⟨Z3548,(R (R Z7253 u46 46) u94 94),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5154 u106 106) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1822 4),(R Z5677 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z6800,Z2649,Z2649⟩,⟨Z3763,(R Z7424 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4228 u87 87),Z7720,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z5284 u87 87),Z1090,Z1090⟩,⟨(R u103 Z2058 103),Z5838,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4558 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1336 u94 94),Z5410,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2258,Z6266,Z2258,Z2258⟩,⟨(R u128 Z3247 128),(R Z7134 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u14 Z607 14),(R Z5057 u87 87),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u15 Z1569 15),Z5531,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2454,(R Z6727 u46 46),Z2454,Z2454⟩,⟨Z3593,(R Z7290 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),Z5173,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R Z6843 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3826,(R (R Z7449 u46 46) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4290,(R Z7774 u52 52),(R u68 Z162 68)⟩,⟨Z1130,(R (R Z5304 u87 87) u124 124),Z1130,Z1130⟩,⟨(R u121 Z2128 121),(R Z5867 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,(R Z7031 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z422 65),Z4594,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,(R Z5445 u91 91),Z1364,Z1364⟩,⟨(R Z2319 u46 46),Z6358,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z660 14),Z5086,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,Z6749,Z2493,Z2493⟩,⟨Z3674,Z7334,Z3674,Z3674⟩⟩,⟨⟨Z911,(R (R Z5198 u87 87) u106 106),Z911,Z911⟩,⟨Z1925,(R Z5768 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2745 117),Z6888,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3861,(R Z7481 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4343 u91 91),(R (R Z7844 u46 46) u52 52),(R u65 Z207 65)⟩,⟨Z1235,Z5338,Z1235,Z1235⟩,⟨Z2204,(R Z6013 u46 46),Z2204,Z2204⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),(R Z7066 u52 52),(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4638 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1447,(R Z5474 u91 91),Z1447,Z1447⟩,⟨Z2377,Z6514,Z2377,Z2377⟩,⟨Z3467,Z7197,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z713 15),Z5109,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1741,Z5580,Z1741,Z1741⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6775 u46 46),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3727,Z7385,Z3727,Z3727⟩⟩,⟨⟨Z970,(R (R Z5221 u87 87) u91 91),Z970,Z970⟩,⟨Z1970,Z5790,Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z6912,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3884,(R Z7544 u52 52),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4190 u87 87),(R (R Z7648 u46 46) u94 94),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R (R Z5270 u87 87) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2026 103),(R Z5820 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),Z6938,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4476 u106 106),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1300,Z5390,Z1300,Z1300⟩,⟨Z2237,(R Z6153 u46 46),Z2237,Z2237⟩,⟨Z3211,(R Z7108 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),Z4704,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1510 14),(R (R Z5500 u91 91) u124 124),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2422 u39 39),(R Z6666 u52 52),(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5158,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1833 4),(R Z5684 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6818,Z2663,Z2663⟩,⟨Z3780,(R Z7430 u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4247 u87 87),(R (R Z7739 u52 52) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R (R Z5289 u87 87) u124 124),Z1100,Z1100⟩,⟨Z2083,(R Z5844 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4564 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1340 u94 94),Z5417,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2267,(R Z6278 u46 46),Z2267,Z2267⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7159 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z645,(R Z5064 u87 87),Z645,Z645⟩,⟨(R u15 Z1573 15),(R Z5545 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2472,Z6734,Z2472,Z2472⟩,⟨Z3601,(R Z7297 u94 94),Z3601,Z3601⟩⟩,⟨⟨Z882,Z5178,Z882,Z882⟩,⟨(R u53 Z1888 53),(R Z5753 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R Z6852 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3830,(R Z7457 u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4304 u124 124),(R (R Z7792 u46 46) u52 52),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z5311 u87 87) u124 124),Z1146,Z1146⟩,⟨Z2145,Z5958,Z2145,Z2145⟩,⟨(R u57 Z3003 57),Z7042,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4610 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,(R (R Z5451 u91 91) u124 124),Z1396,Z1396⟩,⟨Z2323,Z6406,Z2323,Z2323⟩,⟨Z3359,Z7183,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z669 14),(R Z5093 u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2497 128),Z6755,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3691,Z7350,Z3691,Z3691⟩⟩,⟨⟨Z916,(R Z5206 u87 87),Z916,Z916⟩,⟨(R Z1945 u46 46),(R Z5773 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),(R Z6897 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3868,Z7490,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4347 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1245 57),Z5356,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,Z6054,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7071,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4646,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1470,(R Z5480 u91 91),Z1470,Z1470⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6546 u94 94),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3495,Z7218,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z717 15),(R Z5128 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1761,(R Z5663 u106 106),Z1761,Z1761⟩,⟨Z2601,Z6781,Z2601,Z2601⟩,⟨Z3737,(R (R Z7393 u46 46) u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z982 4),(R Z5227 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z5796,Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z6917,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z4126,(R Z7574 u46 46),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4199 u87 87),Z7657,(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R (R Z5275 u87 87) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R Z6942 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4506,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u58 58),Z5397,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2241,(R Z6194 u94 94),Z2241,Z2241⟩,⟨(R Z3234 u64 64),Z7119,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4722 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1520 14),(R (R Z5507 u91 91) u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u103 Z2432 103),(R Z6682 u52 52),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3574,Z7267,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),Z5163,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),Z5688,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6824,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3786,Z7439,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4251 u87 87),(R Z7756 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z5293 u87 87),Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R Z5851 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2942 121),Z7004,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4582 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R Z5423 u91 91),Z1346,Z1346⟩,⟨(R (R Z2291 u106 106) u124 124),Z6306,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3319,(R Z7165 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5072 u87 87),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5550 u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6738 u94 94),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3641,Z7301,Z3641,Z3641⟩⟩,⟨⟨Z894,Z5185,Z894,Z894⟩,⟨(R u117 Z1905 117),(R Z5759 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z6870 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3835,Z7463,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4314 u91 91),(R Z7815 u52 52),(R u68 Z170 68)⟩,⟨Z1182,(R Z5319 u91 91),Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z5978,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3014 57),(R Z7049 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4615,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1404,(R (R Z5465 u91 91) u106 106),Z1404,Z1404⟩,⟨Z2334,(R Z6442 u52 52),Z2334,Z2334⟩,⟨Z3422,Z7189,Z3422,Z3422⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5097 u91 91),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1706,(R Z5569 u124 124),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6762 u52 52),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3710,(R (R Z7358 u46 46) u94 94),Z3710,Z3710⟩⟩,⟨⟨Z932,(R (R (R Z5212 u87 87) u91 91) u106 106),Z932,Z932⟩,⟨Z1954,(R Z5778 u106 106),Z1954,Z1954⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6904,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3876,Z7509,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z228,(R Z4366 u91 91),Z228,Z228⟩,⟨(R u57 Z1254 57),(R Z5373 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7077,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4661 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R (R Z5485 u91 91) u124 124),Z1485,Z1485⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6554 u46 46) u94 94),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3531,(R Z7228 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z721 15),(R Z5135 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1765,(R Z5667 u106 106),Z1765,Z1765⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3750,Z7411,Z3750,Z3750⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5234 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2008 103),Z5801,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2806,Z6923,Z2806,Z2806⟩,⟨Z4134,(R Z7586 u52 52),Z4134,Z4134⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35220 ok35220)
