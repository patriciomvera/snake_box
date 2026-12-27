import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s23095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135001673023848492) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 138546787336246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 1153018271965249562) (lf 5302231115) (lf 5302231115)) (lf 2056419)) (node (node (lf 1812045835) (lf 98967589650476) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 1022424876948422668) (lf 34637770711055) (lf 34637770711055)) (lf 941365585509941392) (lf 3211529)) (node (node (lf 12013723795) (lf 117661435084876) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1022435874480783408) (lf 1531963) (lf 1531963)) (lf 977398781112287384) (lf 3440955)) (node (node (lf 4228112411) (lf 7600977387255553949740) (lf 4228112411) (lf 4228112411)) (node (lf 466993) (lf 1153040261258608652) (lf 466993) (lf 466993)) (lf 892971) (lf 3482023))) (node (node (node (lf 1335431) (lf 116557158711350) (lf 1335431) (lf 1335431)) (node (lf 1384613) (lf 9372080998813587701818) (lf 1384613) (lf 1384613)) (node (lf 114912724082829) (lf 7674638259462424887334) (lf 114912724082829) (lf 114912724082829)) (lf 7986798679)) (node (node (lf 9887797121270329483268) (lf 12482723886) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 1022413882368851988) (lf 3691421747) (lf 3691421747)) (lf 1744981) (lf 3195157)) (node (node (lf 954862087049461892) (lf 139652204838996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094124085) (lf 855787289937690684) (lf 4094124085) (lf 4094124085)) (lf 8523620431) (lf 3162439)) (node (node (lf 855771350710796430) (lf 102258474139694) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 1153012773601722382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859755) (lf 3539325))) (node (node (node (lf 122887) (lf 116557158940756) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 116555749474388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1153025970023153712) (lf 1695823) (lf 1695823)) (lf 2072701)) (node (node (lf 711647915559436422) (lf 117659824472116) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 1022435872735952918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 990910679573217476) (lf 3211553)) (node (node (lf 1253401) (lf 15301738596) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 1022424880303865918) (lf 138551150198964) (lf 138551150198964)) (lf 827491) (lf 3211609)) (node (node (lf 11476983971) (lf 138546787336238) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 7969669061156398088212) (lf 56630687948871) (lf 56630687948871)) (lf 15906676941) (lf 1089590))) (node (node (node (lf 1253511) (lf 94568603549726) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 1144039658134208608) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 140752253812792) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1153061709118554302)) (node (node (lf 9731956877) (lf 15435874358) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 140752723410980) (lf 34638441930775) (lf 34638441930775)) (lf 972895731106496662) (lf 3522861)) (node (node (lf 14564139161) (lf 963857188119035934) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 140752723837016) (lf 69823216705591) (lf 69823216705591)) (lf 1892455) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 1026919677798645812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 7010456384819777716246) (lf 5436416071) (lf 5436416071)) (lf 16040911055) (lf 1106032)))) (node (node (node (node (lf 286727) (lf 112159112134702) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 139646433361974) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 140752253567002) (lf 13893214411) (lf 13893214411)) (lf 1859763)) (node (node (lf 10403029131) (lf 113261241024556) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1022399588314824718) (lf 1450033) (lf 1450033)) (lf 114912656949392) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 138552156323916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 140749300523056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 138553297895628) (lf 3375425)) (node (node (lf 253975) (lf 927836088755142700) (lf 253975) (lf 253975)) (node (lf 97322144410151951708749891) (lf 6789077437138304417806) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 614443) (lf 3424627))) (node (node (node (lf 1335443) (lf 138547391594550) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1026932871938179148) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 6936804530807277813808) (lf 114912724033677) (lf 114912724033677)) (lf 2105561)) (node (node (lf 918813498284261508) (lf 737326) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 1022424877485293588) (lf 12550840499) (lf 12550840499)) (lf 12544308434414017740820) (lf 3326229)) (node (node (lf 84022336846697872777953286) (lf 138552827412566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570860085) (lf 1130511271226540092) (lf 68723570860085) (lf 68723570860085)) (lf 8523571287) (lf 3342663)) (node (node (lf 104464276177038) (lf 112156629106734) (lf 104464276177038) (lf 104464276177038)) (node (lf 125907840311491) (lf 990888684574605326) (lf 125907840311491) (lf 125907840311491)) (lf 1941613) (lf 3441023))) (node (node (node (lf 1171591) (lf 117656670568534) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 117655261102166) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 1153030368069730352) (lf 5436465167) (lf 5436465167)) (lf 1711436586065690684)) (node (node (lf 927828394254614662) (lf 126455917625396) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995749) (lf 1022420479841370138) (lf 103915996995749) (lf 103915996995749)) (lf 1761367) (lf 3178789)) (node (node (lf 5972893719) (lf 138553901154406) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1022431477776384068) (lf 1564735) (lf 1564735)) (lf 1876195) (lf 3342681)) (node (node (lf 1351717) (lf 1135033558256893998) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 6789194534027151147028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906480301) (lf 13825515598))) (node (node (node (lf 1253509) (lf 102265185058846) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1144052852273938528) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1153035866433257532) (lf 1712209) (lf 1712209)) (lf 17249067261)) (node (node (lf 14026940557) (lf 112162668904506) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1130506871703568422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287348821) (lf 3457327)) (node (node (lf 10404368998033136959498) (lf 1144001175227154462) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866527) (lf 7674485122781442850828) (lf 140200551866527) (lf 140200551866527)) (lf 16040911047) (lf 3424615)) (node (node (lf 8412526040113757855876) (lf 1144013269855109172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 7010555464011580047382) (lf 5973352521) (lf 5973352521)) (lf 13577312605488510795824) (lf 17046683655)))) (node (node (node (node (lf 548875) (lf 125353251864622) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 927843785336537146) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 990888686051000356) (lf 13893197963) (lf 13893197963)) (lf 8389566549)) (node (node (lf 11476787339) (lf 11543511084) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 1022418280012775438) (lf 7583703085) (lf 7583703085)) (lf 5839151171) (lf 3260685)) (node (node (lf 10182981044251920580612) (lf 13825163342) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399583387) (lf 1130506872911527992) (lf 103916399583387) (lf 103916399583387)) (lf 138553297895628) (lf 3424579)) (node (node (lf 17044242358287) (lf 1144008871808598060) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624729795) (lf 7305586271203111387150) (lf 13624729795) (lf 13624729795)) (lf 2056429) (lf 3449251))) (node (node (node (lf 106501) (lf 102263507779642) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 954876378217087054) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 7231970450385677025328) (lf 121509793800333) (lf 121509793800333)) (lf 17181638840)) (node (node (lf 1171471) (lf 917550) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 140752723279892) (lf 12550824083) (lf 12550824083)) (lf 119311307530389) (lf 3277079)) (node (node (lf 118207768879251) (lf 917594) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 1022431477239513148) (lf 8389107757) (lf 8389107757)) (lf 8523571231) (lf 3490125)) (node (node (lf 1297089471254298640) (lf 113256140750894) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 7822338331541218279556) (lf 1153024868229808142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7584194605) (lf 10604306462))) (node (node (node (lf 204817) (lf 138547391594592) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1144031961552912470) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 990910677089189936) (lf 114912858300559) (lf 114912858300559)) (lf 1153060609606910172)) (node (node (lf 3288473615) (lf 12482723894) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 1022435873004388378) (lf 103916265447573) (lf 103916265447573)) (lf 48934106488855) (lf 3309861)) (node (node (lf 466969) (lf 139654889193596) (lf 466969) (lf 466969)) (node (lf 8523341883) (lf 1022435875957178438) (lf 8523341883) (lf 8523341883)) (lf 1876069) (lf 3539291)) (node (node (lf 88253503491431971867082756) (lf 9297996781644673400884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 1153018271562596372) (lf 127008023109831) (lf 127008023109831)) (lf 7584211023) (lf 1106010))) (node (node (node (lf 1384593) (lf 10603937822) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 138001326563388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434569) (lf 140752253861950) (lf 62127843434569) (lf 62127843434569)) (lf 3260675)) (node (node (lf 1543675923) (lf 12482986042) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 140752723427366) (lf 3825655861) (lf 3825655861)) (lf 12691760790363645214744) (lf 3408183)) (node (node (lf 837756402512576650) (lf 94564442816556) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 1153003977374351372) (lf 139650796044446) (lf 139650796044446)) (lf 1892553) (lf 3391851)) (node (node (lf 56628540153895) (lf 1144013269855240244) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646791) (lf 7010591492808599076886) (lf 1646791) (lf 1646791)) (lf 958563) (lf 86870344990750)))) (node (node (node (node (lf 1204357) (lf 98964972421172) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 102262098313274) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 7674692301558441803812) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7852433461)) (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879678096) (lf 1022431474152505358) (lf 11879678096) (lf 11879678096)) (lf 14295916691) (lf 3244303)) (node (node (lf 117110136316053) (lf 139651802185806) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150619963546) (lf 1022431476971077688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6510305311) (lf 3227973)) (node (node (lf 87421577519247) (lf 1135001672419770412) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 6789095451536813932558) (lf 46734412161093) (lf 46734412161093)) (lf 2056431) (lf 3391869))) (node (node (node (lf 1155205) (lf 113258623926350) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 1035941170838765646) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 990895283926171696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007675)) (node (node (lf 81605370723245044590043142) (lf 102266661453876) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538930286629) (lf 1022420479572934678) (lf 33538930286629) (lf 33538930286629)) (lf 121510599237829) (lf 3195163)) (node (node (lf 7895918115861830975622) (lf 15435874400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021037) (lf 120958896332860) (lf 139100906021037) (lf 139100906021037)) (lf 6510288977) (lf 3424597)) (node (node (lf 3422855203) (lf 117653784674350) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172896167501956) (lf 1153035863346249742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8389501005) (lf 1105966))) (node (node (node (lf 598041) (lf 1135032459349426276) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 1135033558256894042) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813078204559) (lf 7674692312553558081592) (lf 113813078204559) (lf 113813078204559)) (lf 2089087)) (node (node (lf 5435957261) (lf 14362001462) (lf 5435957261) (lf 5435957261)) (node (lf 846777897163571348) (lf 1022420480512458788) (lf 846777897163571348) (lf 846777897163571348)) (lf 119311441649815) (lf 3309863)) (node (node (lf 12416393367) (lf 927828391100006430) (lf 12416393367) (lf 12416393367)) (node (lf 4228243487) (lf 140751447810128) (lf 4228243487) (lf 4228243487)) (lf 15906676933) (lf 3514795)) (node (node (lf 125905692565667) (lf 927840486801653812) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 1153024868632461332) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449927727) (lf 15301910628))) (node (node (node (lf 1646761) (lf 10604118046) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 1022413881831981068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 990910679236673616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3514795)) (node (node (lf 10403094675) (lf 12483166266) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 1130506872374657072) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 14564384969) (lf 3178809)) (node (node (lf 102264984453258) (lf 9371756731943835041836) (lf 102264984453258) (lf 102264984453258)) (node (lf 516145) (lf 1153018271025725452) (lf 516145) (lf 516145)) (lf 126459139653800) (lf 3375473)) (node (node (lf 88859811084653856798556166) (lf 113256140750902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1153035863883120662) (lf 14564335817) (lf 14564335817)) (lf 974899) (lf 837764097616855084))))) (node (node (node (node (node (lf 155653) (lf 98964972404782) (lf 155653) (lf 155653)) (node (lf 126455112851590) (lf 138546787385398) (lf 126455112851590) (lf 126455112851590)) (node (lf 5167996995) (lf 1153022670011826202) (lf 5167996995) (lf 5167996995)) (lf 2056403)) (node (node (lf 2885787659) (lf 11543167020) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 1022431474018287628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 941365585509941392) (lf 3227913)) (node (node (lf 14161207443) (lf 13690994764) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 124809335144496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6107586587) (lf 3473723)) (node (node (lf 253979) (lf 7896125292435443646508) (lf 253979) (lf 253979)) (node (lf 1441185969646010416) (lf 5682272792713718054926) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 909411) (lf 3539313))) (node (node (node (lf 1204363) (lf 8926265398) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 8412643151291691417676) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 1153018272770555942) (lf 121509793849485) (lf 121509793849485)) (lf 7986798647)) (node (node (lf 112709673787531) (lf 13825065006) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959857203) (lf 1022418280415428628) (lf 3959857203) (lf 3959857203)) (lf 48933972254741) (lf 3227925)) (node (node (lf 954862087250813060) (lf 14362034262) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094124077) (lf 1022421581634715708) (lf 4094124077) (lf 4094124077)) (lf 6510207007) (lf 3211591)) (node (node (lf 87421510402190) (lf 138546787041326) (lf 87421510402190) (lf 87421510402190)) (node (lf 97926681115941660810297348) (lf 6936768483318561112078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056395) (lf 3359103))) (node (node (node (lf 188423) (lf 117656670388310) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 1135023662652145748) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465223) (lf 990899681972748336) (lf 5436465223) (lf 5436465223)) (lf 1711436586065756268)) (node (node (lf 7600770206283894702214) (lf 12080332852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 1022407285701640218) (lf 103916265447603) (lf 103916265447603)) (lf 990910679573217428) (lf 3244321)) (node (node (lf 1677910037) (lf 138553766936676) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198956) (lf 1022431477373730878) (lf 138551150198956) (lf 138551150198956)) (lf 843875) (lf 3227993)) (node (node (lf 12013854883) (lf 7516979246) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 7010501419716539875348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676909) (lf 1105974))) (node (node (node (lf 1384583) (lf 10603577374) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 1135033558256894048) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 1153025970828460092) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140754603163838)) (node (node (lf 11879456911) (lf 917558) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 1022418281623388198) (lf 31339772698647) (lf 31339772698647)) (lf 118761685827734) (lf 3359023)) (node (node (lf 1269787) (lf 9371909846634584522782) (lf 1269787) (lf 1269787)) (node (lf 34638576082975) (lf 17181728988) (lf 34638576082975) (lf 34638576082975)) (lf 13208400242012121219142) (lf 3506533)) (node (node (lf 8412490009117514285188) (lf 1035926877187604532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 990876590483390486) (lf 5973286983) (lf 5973286983)) (lf 17114718415) (lf 16912523388)))) (node (node (node (node (lf 548871) (lf 113258623778862) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 7600977394952135344186) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 7674593222366639472676) (lf 13758980291) (lf 13758980291)) (lf 1728691)) (node (node (lf 11476770955) (lf 116559775957036) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1022401787338113038) (lf 3288719405) (lf 3288719405)) (lf 1728595) (lf 3178765)) (node (node (lf 1220629) (lf 139651667968076) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 140754334122032) (lf 105016045559987) (lf 105016045559987)) (lf 14832795852) (lf 3408193)) (node (node (lf 4228112399) (lf 94565516918828) (lf 4228112399) (lf 4228112399)) (node (lf 13356277955) (lf 6936651389728249266190) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 3539315))) (node (node (node (lf 1597587) (lf 138547525812278) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 9298185946023162839116) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 7010591507102250238000) (lf 130306960662733) (lf 130306960662733)) (lf 2105529)) (node (node (lf 7527046280383705464964) (lf 786478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 1022431474555158548) (lf 12148170915) (lf 12148170915)) (lf 12544308436063486509076) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860077) (lf 891816086956720188) (lf 68723570860077) (lf 68723570860077)) (lf 6107619359) (lf 3391821)) (node (node (lf 794655) (lf 1135019264605519918) (lf 794655) (lf 794655)) (node (lf 125908377182403) (lf 1153018271159943182) (lf 125908377182403) (lf 125908377182403)) (lf 7584194661) (lf 3473791))) (node (node (node (lf 1237127) (lf 8926265434) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 1144031961552732246) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214671) (lf 7969930285327948841008) (lf 5302214671) (lf 5302214671)) (lf 14020088513050675347516)) (node (node (lf 1187857) (lf 12080513076) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 1130506870898262042) (lf 103915996995733) (lf 103915996995733)) (lf 5973401671) (lf 3195173)) (node (node (lf 204821) (lf 139653412798566) (lf 204821) (lf 204821)) (node (lf 4228341815) (lf 1022435875822960708) (lf 4228341815) (lf 4228341815)) (lf 1892579) (lf 3359067)) (node (node (lf 55528357437477) (lf 138546787516462) (lf 55528357437477) (lf 55528357437477)) (node (lf 118211393167559) (lf 6936768486617095995412) (lf 118211393167559) (lf 118211393167559)) (lf 1957999) (lf 14228168788))) (node (node (node (lf 1384581) (lf 112160789856286) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 9298194966416557129828) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 990910677894496316) (lf 53331750412365) (lf 53331750412365)) (lf 17249059068)) (node (node (lf 14027202705) (lf 113262180548666) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 1022421580158320678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12691792317210438565960) (lf 3522863)) (node (node (lf 10404369013426299748362) (lf 1144001175227203614) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819316894) (lf 6051198665889813790732) (lf 12819316894) (lf 12819316894)) (lf 15503777959) (lf 3457383)) (node (node (lf 1368103) (lf 9298185932829023305780) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 7674638250666331865110) (lf 13490512069) (lf 13490512069)) (lf 1657386792661942320) (lf 17046757502)))) (node (node (node (node (lf 286739) (lf 8926396462) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 9298086856935755857978) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1153018272636338212) (lf 1679437) (lf 1679437)) (lf 8389566517)) (node (node (lf 13624270987) (lf 125355869110316) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 846754801915494414) (lf 7583703057) (lf 7583703057)) (lf 6107586627) (lf 3293453)) (node (node (lf 83418980840614172431630340) (lf 13825212494) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276699) (lf 1022421581366280248) (lf 105015911276699) (lf 105015911276699)) (lf 6510305367) (lf 3490115)) (node (node (lf 2080595991) (lf 1026915280557473836) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 7969669057857863204878) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 3187075))) (node (node (node (lf 172037) (lf 1135009369605242938) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 963883577471844430) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629901) (lf 7305757426680649449520) (lf 130306960629901) (lf 130306960629901)) (lf 1024123)) (node (node (lf 43432789811215) (lf 16912449582) (lf 43432789811215) (lf 43432789811215)) (node (lf 837768498751226002) (lf 1022401787874983958) (lf 837768498751226002) (lf 837768498751226002)) (lf 121510330785989) (lf 3293463)) (node (node (lf 118208171548823) (lf 16912449626) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570810925) (lf 972880880249536572) (lf 68723570810925) (lf 68723570810925)) (lf 5839118367) (lf 3260753)) (node (node (lf 1335331) (lf 1035941170838618158) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 990896381156114446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501029) (lf 11543814188))) (node (node (node (lf 335889) (lf 139646433230853) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 7516979290) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967751) (lf 1153040263674527792) (lf 131405666967751) (lf 131405666967751)) (lf 1153060609606910140)) (node (node (lf 5435957263) (lf 13690830902) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1022413883442593828) (lf 101716973625493) (lf 101716973625493)) (lf 5839052823) (lf 3162407)) (node (node (lf 729113) (lf 774706000413687838) (lf 729113) (lf 729113)) (node (lf 4228309039) (lf 124809335324742) (lf 4228309039) (lf 4228309039)) (lf 13134604257418382426180) (lf 3162463)) (node (node (lf 88255274378863047984037892) (lf 9371783757939645825076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 7010591491709087449108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584210991) (lf 1089632))) (node (node (node (lf 1646737) (lf 10603986974) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1022398488668962828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 990906280384790596) (lf 62128917192783) (lf 62128917192783)) (lf 3416479)) (node (node (lf 1812111379) (lf 12483035194) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 1022418282294476848) (lf 31339772813353) (lf 31339772813353)) (lf 12691792317210438467608) (lf 3424567)) (node (node (lf 86871821664394) (lf 1135001672419229740) (lf 86871821664394) (lf 86871821664394)) (node (lf 17047216286) (lf 1153011673955860492) (lf 17047216286) (lf 17047216286)) (lf 1892521) (lf 3457387)) (node (node (lf 30239724199971) (lf 9372080995515052818484) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399365) (lf 1153022669743390742) (lf 14027399365) (lf 14027399365)) (lf 958547) (lf 1134993976442454046)))) (node (node (node (node (lf 1335429) (lf 954862085975212084) (lf 1335429) (lf 1335429)) (node (lf 1384615) (lf 1135009369000984634) (lf 1384615) (lf 1384615)) (node (lf 12249124497688531386380) (lf 1153024869706203172) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523800679)) (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (node (lf 11879645328) (lf 140752723230734) (lf 11879645328) (lf 11879645328)) (lf 14430134467) (lf 3260687)) (node (node (lf 810731505810817156) (lf 14227816532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 1022435875017654328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6510272591) (lf 3260741)) (node (node (lf 105014032031895) (lf 1144008871808729132) (lf 105014032031895) (lf 105014032031895)) (node (lf 55531042054213) (lf 7010456380421731205134) (lf 55531042054213) (lf 55531042054213)) (lf 1958091) (lf 3416479))) (node (node (node (lf 1220741) (lf 113258624057422) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 113257214640206) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1153024870511509552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072827)) (node (node (lf 113809185431691) (lf 112162266251316) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538930286613) (lf 1022424877619511318) (lf 33538930286613) (lf 33538930286613)) (lf 121510599237781) (lf 3244315)) (node (node (lf 963853893275631750) (lf 917600) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100905971885) (lf 140750105632828) (lf 139100905971885) (lf 139100905971885)) (lf 794713) (lf 3473749)) (node (node (lf 11208532131) (lf 117654187327534) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1153040261392826382) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 12080685108))) (node (node (node (lf 598057) (lf 138547391594608) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 138546787516506) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532684431) (lf 1153024871048380472) (lf 131405532684431) (lf 131405532684431)) (lf 14093884496544902529086)) (node (node (lf 401425) (lf 737334) (lf 401425) (lf 401425)) (node (lf 828761849185206420) (lf 1022424878559035428) (lf 828761849185206420) (lf 828761849185206420)) (lf 118211661586583) (lf 3375405)) (node (node (lf 14563877015) (lf 927828392173748254) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 140752723771472) (lf 8523341871) (lf 8523341871)) (lf 15906676901) (lf 3375461)) (node (node (lf 125906229436579) (lf 954862083492184116) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 1153035863748902932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735087) (lf 15435874309))) (node (node (node (lf 7379454317793767374980) (lf 138549069316126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 846753702403866636) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298454544) (lf 1153040265822011472) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3547567)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1022421580829409328) (lf 12416622761) (lf 12416622761)) (lf 14564384921) (lf 3309881)) (node (node (lf 1302559) (lf 1135001672419295276) (lf 1302559) (lf 1302559)) (node (lf 4094107697) (lf 1153022669072302092) (lf 4094107697) (lf 4094107697)) (lf 909421) (lf 3408241)) (node (node (lf 88859811120682653817520134) (lf 113257214492726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712329) (lf 6936768489915630878746) (lf 1712329) (lf 1712329)) (lf 811059) (lf 954857687928700972))))) (node (node (node (node (node (lf 90119) (lf 8925921326) (lf 90119) (lf 90119)) (node (lf 126455045701766) (lf 1135033558256894006) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107537483) (lf 1153024869035114522) (lf 6107537483) (lf 6107537483)) (lf 2056371)) (node (node (lf 1812062219) (lf 102266124582956) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 1022435872064864268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 114912791199888) (lf 3260681)) (node (node (lf 12013756563) (lf 126457528238156) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 140749300326448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12765696388194831515674) (lf 3522875)) (node (node (lf 2080563215) (lf 8486421102795223040044) (lf 2080563215) (lf 2080563215)) (node (lf 1597507) (lf 6124994650483552600078) (lf 1597507) (lf 1597507)) (lf 909355) (lf 3359091))) (node (node (node (lf 1335435) (lf 125353251864630) (lf 1335435) (lf 1335435)) (node (lf 1450153) (lf 9298113888429124780108) (lf 1450153) (lf 1450153)) (node (lf 121510062301381) (lf 1153024869840420902) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575)) (node (node (lf 112711552835723) (lf 14227767342) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187619) (lf 846758100450377748) (lf 3557187619) (lf 3557187619)) (lf 12544308436063486623812) (lf 3277077)) (node (node (lf 1237015) (lf 14362083414) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 882808887701962812) (lf 8389107771) (lf 8389107771)) (lf 8523620383) (lf 3227975)) (node (node (lf 104464276209814) (lf 1144016568389681198) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926681115943860034904068) (lf 7010555459613533536270) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1663147) (lf 3383707))) (node (node (node (lf 319495) (lf 117656670437462) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 9298194957620464107604) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 1153029268558086192) (lf 44535523106831) (lf 44535523106831)) (lf 14020088513050675347516)) (node (node (lf 927820697673220230) (lf 12080382004) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 1022413882771505178) (lf 101716973740197) (lf 101716973740197)) (lf 972894631594852500) (lf 3277089)) (node (node (lf 204823) (lf 139653278580836) (lf 204823) (lf 204823)) (node (lf 1135011022429913260) (lf 140752723623998) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 811075) (lf 3277145)) (node (node (lf 12013887651) (lf 138546787385390) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 7231862348601457147924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980484301) (lf 12483338298))) (node (node (node (lf 1646727) (lf 98966650126366) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 1144040757645852768) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 1153029269363392572) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1153061709118554302)) (node (node (lf 14026940559) (lf 16912449590) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 846767996055027750) (lf 34638307581975) (lf 34638307581975)) (lf 118211594469526) (lf 3408175)) (node (node (lf 50031738740763) (lf 86867861782558) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705583) (lf 6493893502061884063756) (lf 69823216705583) (lf 69823216705583)) (lf 13208400242012121219110) (lf 3359079)) (node (node (lf 8412526037914533249156) (lf 98963563479092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 1153006177068728342) (lf 5436416069) (lf 5436416069)) (lf 1657386792662171728) (lf 16912539772)))) (node (node (node (node (lf 155659) (lf 116557158711342) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 918836585008037946) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 6936768495413189017636) (lf 13758980235) (lf 13758980235)) (lf 137454121795762)) (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 1022408384407977998) (lf 62125695688749) (lf 62125695688749)) (lf 5839167571) (lf 3195149)) (node (node (lf 46732801122323) (lf 116562057658446) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559963) (lf 846777891659677752) (lf 105016045559963) (lf 105016045559963)) (lf 16913244372) (lf 3522881)) (node (node (lf 253967) (lf 94565516967980) (lf 253967) (lf 253967)) (node (lf 13624713411) (lf 7010438366023221690382) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 3252619))) (node (node (node (lf 1597603) (lf 139646432886791) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 9298194953222417596492) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301325) (lf 7674674293757002055728) (lf 121510062301325) (lf 121510062301325)) (lf 17248755897)) (node (node (lf 918828891447050372) (lf 15301640238) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 1022435872601735188) (lf 12148170899) (lf 12148170899)) (lf 121510599237843) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 786522) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 1022425979681292348) (lf 4094074925) (lf 4094074925)) (lf 8523571279) (lf 3440973)) (node (node (lf 794649) (lf 963883575726948398) (lf 794649) (lf 794649)) (node (lf 117111747322053) (lf 7010591488410552565774) (lf 117111747322053) (lf 117111747322053)) (lf 8389533805) (lf 3539327))) (node (node (node (lf 1368199) (lf 8926396506) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 117655261151318) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 990906279042613296) (lf 5302181903) (lf 5302181903)) (lf 141304224522429)) (node (node (lf 1140973581) (lf 138550545711156) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 1022424877887946778) (lf 99517816152213) (lf 99517816152213)) (lf 7986683991) (lf 3227941)) (node (node (lf 3825410069) (lf 16912449648) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 124809335308356) (lf 4228341807) (lf 4228341807)) (lf 1859779) (lf 3391835)) (node (node (lf 55528894308389) (lf 139646433361966) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 7674638249566820237332) (lf 118211393151171) (lf 118211393151171)) (lf 7584211047) (lf 14362402902))) (node (node (node (lf 1646725) (lf 113260301500446) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 9371981942711529554020) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1153040264479834172) (lf 62127843434573) (lf 62127843434573)) (lf 3162371)) (node (node (lf 936845489248256140) (lf 116560715481146) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730988573316399126) (lf 1022424878693253158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 103971162662587912732344344) (lf 3473717)) (node (node (lf 102815008776339) (lf 954857684640055340) (lf 102815008776339) (lf 102815008776339)) (node (lf 17047216314) (lf 7231790286609372577804) (lf 17047216314) (lf 17047216314)) (lf 1071983720075411622) (lf 3539303)) (node (node (lf 30239321546787) (lf 9371972909123995729972) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399367) (lf 990888685111476246) (lf 14027399367) (lf 14027399367)) (lf 1657386792527724592) (lf 86870344450078)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547391594542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9298113878533520130106) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 7010591500505180471332) (lf 42336231399437) (lf 42336231399437)) (lf 7852564565)) (node (node (lf 11476885643) (lf 126455380754476) (lf 11476885643) (lf 11476885643)) (node (lf 97318323159184) (lf 1022420479036063758) (lf 97318323159184) (lf 97318323159184)) (lf 14430150867) (lf 3162383)) (node (node (lf 10182981059645284720644) (lf 13825343566) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227824150620029098) (lf 1022424879901212728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6510305359) (lf 3178821)) (node (node (lf 4228112411) (lf 9298194935630231552044) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 990874390923231246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941675) (lf 3219847))) (node (node (node (lf 303109) (lf 112159112429644) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 113257214591054) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 7674692308155511570480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1040507)) (node (node (lf 81604190059559036492267526) (lf 17046683694) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 1130494776001740822) (lf 1482805) (lf 1482805)) (lf 121510330785941) (lf 3326231)) (node (node (lf 118208171532435) (lf 17046683738) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399665325) (lf 1022435875286089788) (lf 103916399665325) (lf 103916399665325)) (lf 8523538463) (lf 3342673)) (node (node (lf 2617548835) (lf 113257214492718) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1153025967741452302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693645) (lf 11543830572))) (node (node (node (lf 598033) (lf 139646433230855) (lf 598033) (lf 598033)) (node (lf 90673421238059478307602444) (lf 139646433230938) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 140752253747248) (lf 114912858267791) (lf 114912858267791)) (lf 1153060609606779068)) (node (node (lf 139277) (lf 13825065014) (lf 139277) (lf 139277)) (node (lf 103915996881045) (lf 1022418281489170468) (lf 103915996881045) (lf 103915996881045)) (lf 119311441748167) (lf 3227943)) (node (node (lf 5973155865) (lf 1134993975837835294) (lf 5973155865) (lf 5973155865)) (node (lf 4228309023) (lf 1022435876628267088) (lf 4228309023) (lf 4228309023)) (lf 13134604257418382426148) (lf 3244383)) (node (node (lf 88255274414891845003001860) (lf 9371864822732938641460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1153022669609173012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735143) (lf 786439))) (node (node (node (lf 1384601) (lf 125354929586206) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 1022401787203895308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 1153035866970128452) (lf 62127843418185) (lf 62127843418185)) (lf 3449251)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 846773493613166640) (lf 3825655849) (lf 3825655849)) (lf 12691792317210304249880) (lf 3473719)) (node (node (lf 102265185853586) (lf 1144008871808188460) (lf 102265185853586) (lf 102265185853586)) (node (lf 516157) (lf 6936768482219049484300) (lf 516157) (lf 516157)) (lf 1876169) (lf 3506539)) (node (node (lf 56628540203047) (lf 102261024309302) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 1153024868766679062) (lf 14564270277) (lf 14564270277)) (lf 958515) (lf 94566925844524)))) (node (node (node (node (lf 1138823) (lf 102263507337270) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 1135009369001033786) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 1153035864822644772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523800663)) (node (node (lf 9887652990688889487364) (lf 12080021550) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318323159184) (lf 140754333843470) (lf 97318323159184) (lf 97318323159184)) (lf 14430134419) (lf 3326223)) (node (node (lf 954846693886673028) (lf 14227865684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 124809335210040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8523620439) (lf 3293509)) (node (node (lf 105014032031887) (lf 1135006070465789998) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042086981) (lf 1153006176531857422) (lf 55531042086981) (lf 55531042086981)) (lf 1958059) (lf 3441021))) (node (node (node (lf 1351813) (lf 1135020364721520718) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 1035941171509903438) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 7674701315354766327856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089211)) (node (node (lf 113810124972175) (lf 113261777895476) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 1022425977131155478) (lf 31339638464533) (lf 31339638464533)) (lf 119311307415701) (lf 3277083)) (node (node (lf 963857191877664902) (lf 16912449632) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916332548268) (lf 140752723607612) (lf 103916332548268) (lf 103916332548268)) (lf 794705) (lf 3490133)) (node (node (lf 11476967587) (lf 6443188270) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 140752253468686) (lf 47834058006599) (lf 47834058006599)) (lf 7315497005) (lf 12080021511))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238768) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 139646433362010) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 1153025970560024632) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141304358887615)) (node (node (lf 663569) (lf 786486) (lf 663569) (lf 663569)) (node (lf 846776247694688404) (lf 1022431475628900388) (lf 846776247694688404) (lf 846776247694688404)) (lf 118761685926086) (lf 3440941)) (node (node (lf 12416393365) (lf 954849989938020382) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148527) (lf 140751448006736) (lf 34638576148527) (lf 34638576148527)) (lf 15369543845) (lf 3391845)) (node (node (lf 99517413531813) (lf 9371900851529957670964) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 6493947550754970746902) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 15436144742))) (node (node (node (lf 1138699) (lf 139648580960286) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1022420478901846028) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 140752254009424) (lf 114912858316945) (lf 114912858316945)) (lf 3383707)) (node (node (lf 14161191059) (lf 139650460008506) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1022424879364341808) (lf 12416622745) (lf 12416622745)) (lf 14564368585) (lf 3359035)) (node (node (lf 2080595991) (lf 837764095133827116) (lf 2080595991) (lf 2080595991)) (node (lf 499769) (lf 1153024868095590412) (lf 499769) (lf 499769)) (lf 893027) (lf 3441009)) (node (node (lf 127004935774371) (lf 1135023662652096566) (lf 127004935774371) (lf 127004935774371)) (node (lf 1777865) (lf 7674638252865355120666) (lf 1777865) (lf 1777865)) (lf 679987) (lf 1026915281966759980))))) (node (node (node (node (node (lf 155655) (lf 102263507337262) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 138546787516470) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1153035864151556122) (lf 6107553867) (lf 6107553867)) (lf 1859795)) (node (node (lf 9597722763) (lf 112161729380396) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 140752723214348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 114912791167120) (lf 3293449)) (node (node (lf 14161240211) (lf 13691125836) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 140752723509296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 139103053717709) (lf 3350935)) (node (node (lf 4228112407) (lf 927836087681400876) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 6493929531958414721038) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3391859))) (node (node (node (lf 1597579) (lf 8926396470) (lf 1597579) (lf 1597579)) (node (lf 1515689) (lf 1135019264605634636) (lf 1515689) (lf 1515689)) (node (lf 130306155323589) (lf 1153035864956862502) (lf 130306155323589) (lf 130306155323589)) (lf 13798732086115580952630)) (node (node (lf 774698310208405636) (lf 14362001454) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 1022420479438716948) (lf 3959873587) (lf 3959873587)) (lf 12544182333624451366932) (lf 3293461)) (node (node (lf 47832447049751) (lf 14362214486) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064504365) (lf 1022424880169648188) (lf 33539064504365) (lf 33539064504365)) (lf 6107619407) (lf 3260743)) (node (node (lf 104464276209806) (lf 927853678659469358) (lf 104464276209806) (lf 104464276209806)) (node (lf 117111747289283) (lf 7674638246268285353998) (lf 117111747289283) (lf 117111747289283)) (lf 9224444023323630321834) (lf 3408255))) (node (node (node (lf 581639) (lf 117656804655190) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 117654187360342) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 990900781484392496) (lf 7449747535) (lf 7449747535)) (lf 1711436586065756220)) (node (node (lf 927828394321764486) (lf 125356405981236) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716973740181) (lf 846761398985261082) (lf 101716973740181) (lf 101716973740181)) (lf 990910679573102740) (lf 3326241)) (node (node (lf 3825410071) (lf 15435956326) (lf 3825410071) (lf 3825410071)) (node (lf 138551150149804) (lf 1022425980218163268) (lf 138551150149804) (lf 138551150149804)) (lf 811043) (lf 3293529)) (node (node (lf 8338730055520019054755) (lf 1135032458745249838) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 990882087907393556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484269) (lf 12483354682))) (node (node (node (lf 1187973) (lf 10603642910) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 139646433362016) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 1153030368875036732) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 140204511707326)) (node (node (lf 11879456909) (lf 17046683702) (lf 11879456909) (lf 11879456909)) (node (lf 93694038668630720082395158) (lf 1022420480646676518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1777753) (lf 3440943)) (node (node (lf 10404224882845061103626) (lf 86868935524382) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216672815) (lf 6936615359831718608908) (lf 69823216672815) (lf 69823216672815)) (lf 108203214782563297027211302) (lf 3408231)) (node (node (lf 8412526040113556504708) (lf 1135006070466150452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 6936768487716607623190) (lf 5973286981) (lf 5973286981)) (lf 1657386792662171696) (lf 17046741118)))) (node (node (node (node (lf 286731) (lf 8926265390) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 927843784262795322) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 7674638258362913259556) (lf 13893198019) (lf 13893198019)) (lf 8389566565)) (node (node (lf 10403045515) (lf 11543461932) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 1022413881966198798) (lf 7583703087) (lf 7583703087)) (lf 6107603027) (lf 3244301)) (node (node (lf 10182836929063844724740) (lf 117661569302606) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 1022420481854636088) (lf 103916399648923) (lf 103916399648923)) (lf 16913244364) (lf 3547567)) (node (node (lf 516127) (lf 1135001672419639340) (lf 516127) (lf 516127)) (node (lf 14161584323) (lf 7231799294908138962958) (lf 14161584323) (lf 14161584323)) (lf 1941731) (lf 3309943))) (node (node (node (lf 7158066364012550996100) (lf 954865384510095418) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144026463994773580) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 1153022671488221232) (lf 130306155323533) (lf 130306155323533)) (lf 1777849)) (node (node (lf 918828891648401540) (lf 15435874350) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824099) (lf 124809334915092) (lf 12550824099) (lf 12550824099)) (lf 119311307530437) (lf 3227927)) (node (node (lf 84023517546408279848181766) (lf 15301640282) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389107765) (lf 936852083230507068) (lf 8389107765) (lf 8389107765)) (lf 6107553823) (lf 3457357)) (node (node (lf 794641) (lf 113255738097710) (lf 794641) (lf 794641)) (node (lf 125908377247941) (lf 1153022669206519822) (lf 125908377247941) (lf 125908377247941)) (lf 7584194637) (lf 10604290078))) (node (node (node (lf 1630343) (lf 8926396512) (lf 1630343) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 1144031961552781398) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858300615) (lf 1153035865627951152) (lf 114912858300615) (lf 114912858300615)) (lf 139104127525053)) (node (node (lf 139279) (lf 139650057355316) (lf 139279) (lf 139279)) (node (lf 103916265447589) (lf 1022431474957811738) (lf 103916265447589) (lf 103916265447589)) (lf 5973401623) (lf 3260709)) (node (node (lf 5972893717) (lf 17046683760) (lf 5972893717) (lf 5972893717)) (node (lf 4228341791) (lf 140752723673156) (lf 4228341791) (lf 4228341791)) (lf 1859747) (lf 3440987)) (node (node (lf 55528894341157) (lf 1135006070465806388) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 990888684977258516) (lf 127007486173379) (lf 127007486173379)) (lf 8523751535) (lf 1089626))) (node (node (node (lf 1253521) (lf 116558836432926) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 9372081023002843512934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 140752253845564) (lf 53331750412361) (lf 53331750412361)) (lf 3195139)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1022431475763118118) (lf 1515577) (lf 1515577)) (lf 12691792317210438565912) (lf 3359031)) (node (node (lf 102815008776331) (lf 94564040163372) (lf 102815008776331) (lf 102815008776331)) (node (lf 139650796044446) (lf 1153002877862707212) (lf 139650796044446) (lf 139650796044446)) (lf 1892581) (lf 3359083)) (node (node (lf 30239724216359) (lf 9298194940028278063156) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 1153018271696814102) (lf 14564270279) (lf 14564270279)) (lf 974965) (lf 86870344515614)))) (node (node (node (node (lf 1138821) (lf 139646903238702) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 9298122885732774887482) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 7010609514903689986084) (lf 44535388872717) (lf 44535388872717)) (lf 7852564533)) (node (node (lf 13624369291) (lf 11543642156) (lf 13624369291) (lf 13624369291)) (node (lf 11879678120) (lf 1022424877082640398) (lf 11879678120) (lf 11879678120)) (lf 14295916739) (lf 3211535)) (node (node (lf 117110136283283) (lf 138552290541646) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150620029082) (lf 1022425979412856888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8523620443) (lf 3195205)) (node (node (lf 2080563215) (lf 9371981911925203976236) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 1153003977508569102) (lf 1613893) (lf 1613893)) (lf 1958115) (lf 3375485))) (node (node (node (lf 565253) (lf 1135019265209892940) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 1026933971449806926) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 7969840213335401267248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007707)) (node (node (lf 81605370651179753903570950) (lf 12080037940) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661834773) (lf 846759199962005526) (lf 33538661834773) (lf 33538661834773)) (lf 117112149942421) (lf 3162395)) (node (node (lf 711652314142883974) (lf 15301640288) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139100906021045) (lf 1130522266342981692) (lf 139100906021045) (lf 139100906021045)) (lf 12913288357932064948254) (lf 3375445)) (node (node (lf 2885984291) (lf 1135023662652096558) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1153030365788028942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693613) (lf 1089582))) (node (node (node (lf 335897) (lf 125353251962980) (lf 335897) (lf 335897)) (node (lf 97318390292645) (lf 126451354222682) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 7010609525898806263864) (lf 131405666967695) (lf 131405666967695)) (lf 1139548160517701820)) (node (node (lf 3288473613) (lf 14227767350) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571364) (lf 846766896543399972) (lf 846777897163571364) (lf 846777897163571364)) (lf 119311441748119) (lf 3260711)) (node (node (lf 10268893333) (lf 1134993975837900830) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 124809335406672) (lf 8523341879) (lf 8523341879)) (lf 107598678076771388835266596) (lf 3318163)) (node (node (lf 99517413499043) (lf 927840485727911988) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 7010609506107596963860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927759) (lf 1106016))) (node (node (node (lf 1646745) (lf 126454441230366) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 1022407284762116108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1153035867104346182) (lf 62128917192781) (lf 62128917192781)) (lf 3482023)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 1022420481317765168) (lf 3825639465) (lf 3825639465)) (lf 14564384981) (lf 3522871)) (node (node (lf 102265185853578) (lf 9297969755648862617644) (lf 102265185853578) (lf 102265185853578)) (node (lf 516153) (lf 7674638245168773726220) (lf 516153) (lf 516153)) (lf 1876137) (lf 3285391)) (node (node (lf 88858040197222780681601030) (lf 1135019264605519926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 990896381692985366) (lf 1646789) (lf 1646789)) (lf 974947) (lf 94566925910060)))) (node (node (node (node (lf 1204359) (lf 112159112134710) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 1144016568390123578) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 6936768496512700645414) (lf 121510062301387) (lf 121510062301387)) (lf 8523800631)) (node (node (lf 9887797105876965343236) (lf 442414) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1022407285298987028) (lf 1466419) (lf 1466419)) (lf 963886882651390098) (lf 3178773)) (node (node (lf 7822230218758660702340) (lf 14227996756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 140752723574840) (lf 1548349) (lf 1548349)) (lf 6510272543) (lf 3342661)) (node (node (lf 105014031999119) (lf 1144013269854748718) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926090784102505085681668) (lf 7674584203072756809742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1859787) (lf 3473789))) (node (node (node (lf 1613957) (lf 1026937272199315540) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 1135020364117442638) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 990896383437815856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056379)) (node (node (lf 113810124955787) (lf 116560312827956) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661720085) (lf 1022431474689376278) (lf 33538661720085) (lf 33538661720085)) (lf 121510330671253) (lf 3178785)) (node (node (lf 963857191810515078) (lf 17046683744) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1135011022429913260) (lf 140754334220348) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 6510288977) (lf 3178841)) (node (node (lf 12013838499) (lf 7516930094) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 6789077440436839301140) (lf 56630687899719) (lf 56630687899719)) (lf 16980484325) (lf 12080701492))) (node (node (node (lf 1187975) (lf 1144052852743716988) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 1135032458745249888) (lf 103915460059277) (lf 103915460059277)) (node (lf 936862535504150670) (lf 1153035866164822072) (lf 936862535504150670) (lf 936862535504150670)) (lf 140754603163886)) (node (node (lf 5436219409) (lf 15301640246) (lf 5436219409) (lf 5436219409)) (node (lf 846777897163456660) (lf 1022435873675477028) (lf 846777897163456660) (lf 846777897163456660)) (lf 118761685926038) (lf 3457325)) (node (node (lf 14563877013) (lf 963857187716382750) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148511) (lf 124809335472216) (lf 34638576148511) (lf 34638576148511)) (lf 1062975421309026468) (lf 3424613)) (node (node (lf 125906229502117) (lf 98963563429940) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 6789095455934860443670) (lf 4899528773) (lf 4899528773)) (lf 17114718439) (lf 1089648))) (node (node (node (lf 1006739467) (lf 11543101484) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1130506869958737932) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912791199944) (lf 140752254074968) (lf 114912791199944) (lf 114912791199944)) (lf 3178761)) (node (node (lf 10403111059) (lf 113263388508236) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 1022431476434206768) (lf 101716906541208) (lf 101716906541208)) (lf 14564368537) (lf 3391803)) (node (node (lf 2080595983) (lf 9297996777246626889772) (lf 2080595983) (lf 2080595983)) (node (lf 499761) (lf 1153035863212032012) (lf 499761) (lf 499761)) (lf 893003) (lf 3457393)) (node (node (lf 92370185240710) (lf 7516930102) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663051) (lf 990888685379911706) (lf 1663051) (lf 1663051)) (lf 111830139851395718072385586) (lf 94566926385196))))))
set_option maxRecDepth 524288 in
private def p23095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c1ec46638c7a198a332c63d0cc9197e31e865e8ccf18f43334203809a080a0f1c03d03c50c7631f831c8cab18ec32a40ad807202b2054c0390151071e2a781c6872b15341ca41218076048208ec03b0239046e01d811a818b012406240c9809203222b6c54b0ad92dce01d8ca28273012c09c413b809604ea09fc04b027d04f6025813c818f012406340c180920302061c049018502ae01c80aa815f00e4057411f8076047a09bc04b026d048e01d812283c300f40f041e9807a07a20f2c03d03c9079e01e81e6876700fc1d943b1807e0ec21dbc03f076d0ed601f83b4877300fc1dc43158c7e0c5218bc63f062d0c6631f8318863718fc18d466d8c66324a2afc5490abd195e31d86568ca718ec32946518c761942124c03d1ad90916124824516e5024e33680148123030404880930b4d362661782e317dd26664cc828f052225ca4ccc9cb051626621c9c3d70a9a0e4c3064d878b4208ec11c860d1b0b126c24e802e9b0716842cf809919fd360660f8c2905c62f9a227cc5b070230ea1c8c44f07220f526bfc093018535f62db81cf04a135de6bb804f09c529ae2a0854314d535ee27b86309af313dc2714d7789c6137c1c983d49aeb12542624d73882202fc04c4d71896618326b7c4fb09c535b6031802103c935ae00e801f02e535a643d81ab1279192e319864a8f47150c2ec862303ea159237ec6330f4519f633e86fc9acf1b9c1414d658c1e16cc322c6330c89358e37686df8f021b7a6b0cc1b17b20af462d4d5f807600f464e4ce3846217f2323c6330c8d323e1188c8e84b309642d347a38c8a338c3d1464b8c961bf26aec7a10e1a0e0a6adc4d50c19355e0e78d569aa7073c6a94d5999d235426abc5b70a82185c19682a105e215543b0c2c10ec21e043764d55845e0c8c2fe4d538c2e15042db828b04560cb42aa82510dbb1d7c3c886dc9a970a2c6a54d5185420bc41744d4f99c21c0a652cca50bfd1b8e3d286e29a7734ec02e4d4d99421c226a5c22b0505352627b84dc9a8f1e043b046838f1a1a0c02e46c78e6a06c438386c69a4b017469281d09a8b1d7c3c8879c9a87056403d4d4189b206a269fcd2d09e534f639f86ab8f261aaa3c3c79b0f0e17fa695c1b11a561aba350c7950d4134ee69486809a7303c40954cb98c7a32e266cc15b026d1a3666c868c9a6f0a8c15389ce8de71e443794d358c2e1e263c887890bfd34ce34c87438f1a1d0a698c6bf0d2b1e4c34a4d2f836234b63a18d2b8f1a1b0a694c7950d19349e1cb84a49a4b1b2c34044f589ea1a1602e86850e891b363c686cc9a47039403d4c85990a0e0a690c16100f505de27b850c82eb05dc01181749a3f083c0e84d1d8b760cc4324475185620abc20547058e0a1c3c3a846618c7a177c3304d1b81d601ea68cc70f0e0933a637a876b8f021daa2c5c58b19d21c0a673c63906c2339a1afc639054e0d7c18147a38f461bf432dc6350cb617e41814c8999421e5a2fec6390696339a2c4c639069e059464483050b1217f268bc0eb091201e414e4c89869e322233ac5430ce90f061e085629a2b102421a4d1387ee01ea35bc7930d6d1e66342805c8df71d5c37d467d8cfa1b6a3b9c7730b1519ce33987988e971e943a54d118f321e6c3854d0f81fe04fa24bc497093200ba14cc63f06d2199a14bc29900e20a5a686c5db0c6a187c1b3865a881f1044207802e9a1718d430d85d50cb5159e2a185669a13152c2f083d10ad9341e2048cf48edf19f43b7858a8ee3162c14187710f361b923a6c79b0e99102e206840b005d341601581729a070ce42e382709a030a442f34cff8a9a153c017472f8f021cba67ec46908c533ee2f38cf98f321e6c3bd4cf799061de2374c5b10dd2179c37187a50ef133d62e48ccc99e7173c678c6350cb533be2e085a68dd7338c3d1467b8cf61baa676c37b05d11b9e37387698f221da2645c23105051ba6115828d050519de645858a8ceb0f042b342878a86172c2cd865b0f461ea43d5867d0cea19dc3bc87690dd2159c141828707761604058845f08d217a2675c0e7053533a63c0877299cf0a9c1814ce584620a3c1414ce38f4a1e5a670c7810dd11a163bb868499bf0e2c1ea4cdd809a085c0ff40a78072099c0534cdb8d4233663ca86c099af03f407d860c99ab0aa418a4cd38076057403d4cd18ad60fc46604ccf809e0e4420483d2999b18fc11a85a6998f05841fe8cc699971784664c4090b4d33060268cc0998f013410c807a998b03e408d4cc381f2057408d4cc1840200b41eb4cbf809e0fc403d4cbd8ade079265dc039196532e631f836e996f18f43064cb5859e0bfa659c0f905a6046a658ccad015217241384caf861a05c2656c039014d1b2e3ca86ca9957085402681bb04011c863c987208c9719f43cb864a8bfb17f42824ca98c7616fc3294ca787f601ea652c7890f221c02651c0f702411dd603785008cf31cc42c586790ee932863d286fc890b18d4153861f0612324432d447f88fe01cc2424c9f879a00ba646c5410c2e16dc6464c9d85520b7264dc6af0f1a1a62386c67b0e19326632485810605325e0ef8c958a920ebc2af4c938c2616ec199864499231e9c37fc79b0dfd323e1518302991b073c2ab4c8b8f361dc2644c63702ca0c1a643c28b0bb60d6c1c1865b190b1c24641c7a50f45320603780750539) (q (ReplayFast.packedGroup 6 0xf5426c802d17de08046c4812e9ccb1e4c6d68e649cdf03fc66c4e6d897639ae66b811c9c4f16b47134e659cca39a629e8c4e9ccb06bc0d681ab052e08f47328e67844a0a6a732c07300de039c07184c90a7a14ec5bf8bb918fa31ec03f809d0d1e1a2c3578695016e113463b83d509b200ac5fc87771c662f6a6c4c28f08fe104c7318c23008a07bc29d8c5307f2121c06580e501d22eac5bc81ad00fe00c404f8c550d1e10943418c4507be312426c862f1b11398e075848700f20a6a730c5ad1cbf184c1978644885f171c32b4421884210bc2d34e5d842200d402181470f31396e0a780f109a204b2257c4af0c19395e0a180f1032e044472b80b69cb311540624e578d461a6272ac55d0769394e082860c9ca303c40884e4f837e0792726c2cd0235392e10a81fe8d4f12f408e469380b2015402d81d10da21a9c349810f001a0272724c4d90275391e26485009c8b03e408e4e4381ca120a720c0f3022138fe04480a89c7b1b443534e3b80fe02dc04f8e399a521a5a71bc10f1c1604aa71ac06f090138ce25d811c9c6303d40b4812b0d5e1aea717c08701c2030a32dcc831942196a716c5f70bf638ae6788c9199220c0a64fcd851c3a137409a8c9e9c5308740f24e2799f6190a712c40f1c11344e10f81e285830a8417882c0956b06140a28e1f01ea1a64357812a943b00fc68949d1808a010c55a497793a20c8c4bb497f865a0c844bf497d92fa0cc450e4e238af633c2652cca50efd388607a81289c3f021405b4cb981c632e404846818da21a02626cc510a7e313270ecd8509bd386e11882849c3306d40e84e1784c6078a70ac321065a2212709c5bb0c9138460af81229c1f08d418c4e0d821e382e35086ac9c1317842d34e07811205ca093c355024d37b62da8dec9c0b1a44352430585460c841824e0380de0a6a700c4050839049e093862505d537fe2e383390ca537f607f813885d70bc415082ea9bf7171c3294df983920e5c2af4df7839e185c2aa4df586521dfa6f9c6110c8d37c62c086449bdf073c16049938b6616ec4c94ded873a155a6f5c1df05b937a61548d871989379e187860c9bcb06ac49d4de384ee10c42af4de19b0e0c6a6d8c4090bc236c26efc157026d37760fa82829bb7150c31187889bb30aa418b478f8bba1e3a6ebc23b0631375634186989ba7169413a4dd182b604f26e7c28b0705373603784889b970aa416c4dc9861a05d26e3c1df1b8b170c2af457f8afe190a6e1c3370cad370611a83149b7f0aa43064dbd8f4e19cc3214dbb8b66183c3214db9846a33126dbc2391b6b08ec24b4db3811632b26d8c3d108b936be1c783b09b5b177c32f4dab8b760cc43224da9804a0aca375c6eb0c89369e0df81e09b4b0e2c1e94da38c8a32241824da1873a129420c8d9f8e5e1cea6cec4950981366e10d81fe9b3318446584d97873e1c1c02e4d95811e03026c9c3fd0c61364619b836a9b1f03fc6c6c159026d362e11385789aff167418c4d6d84460bfa69cc15d023505c6159802502e1347e04780c89a3b335c08d47958b6a1e52687c1df05ad32f63378696996b154c659c4a50e7a1d8a658c5b90c8532662e28652991f17142838650990f141c1da47a5844a15e23cdc0ff026d1e561ce8552861308c418447938bc6197a3c8c0e3018d1e3e115875288bf166c22f42878c6a0a1a3c6c21f19791e2e3198c988123012404846e9851a1ba23c2c03919611e0631a8c86878318841e0448586c212123bfc639191d1dde0218d388ee700d468f47658c6634723afc15905fd1d760ae8cb28eb3087c65a43078c720c1a2a9c5410aa5043e019810e8ac7150c2b141d3806a074a0eac03503a9074601a81d0874300dc1d0439f806e0e7a1d1c03707450276018809c813f00c404f40a180620282096c043025904ae021812a825f010c0974129808604a2089c033022502d602080b4816f010405b40b9808202e20fcc04503f107ee02281fa83ef01140fb4115806604521d2c037074904460198110878b011c1e243c7808e0f1a1e1c04707850f2602383c88acb150c2b2472b8f361caa3abc79b0eb91a263d286888e671e943b246ef8f4a1bba00ac77700291c6e3bb871a8daf1ddc36b46cf8eee1b3a348c7770d211a6e3bb869a8e4f1ddc39947258eee1c9a38cc78d0e311b563c686d48d5f1e3435746a38f1a1a8a387c78d0e491bde38786f68dc31c3c37046878eb21a1a39ec7590e791cc63ac87308ea71e043b947498f021dfa1c4c79107111ce63c887388e3f1e443af47078e0e1c7a39ac7070e911ca638387348e2f1c1c39446278eae189a36cc7570db11b463ab86d08cdf1e5433747138f2a1c5a35cc7950d71024e3c980928e231e4c3a946d38f261b4a313c78f0c4d17fe3c585fe8d131e142ff43898e220e22343c71307110176344805c8d031a1c02e467f8d020172338c67f00b9005633880148cdf19bc00a43038c720c0a184c63906110c1631c83048c8718cc32146498c661922282c6370a0915562a085548aaf15042ab4391809e0e42681c0491afd33660258cd8814f039c0534cdf809e337a66ac2351a0533460258d0e998b18fc66a4cc38076330a65dc21b19a1328e01d8cc49927057465d41ff809a07fa100c04d04010816026820487af013c1eb43db809e0f6a1eac04f07a90f4e02783d287b3) (ReplayFast.packedGroup 6 0xaf456c4f13966214fc59a4f11885a02a2692c1b51a493c3e06a80dd15053c36071829a9dd30b4c7744a8d808a01045464f0b810e0312784c53d0a762d52556caad0a7e2aaa69ec12b1a7a13b276cc1571db11a3634681b09dd315242a78ee89e0f05140954f058e361ac2781c38115f93c06054802302353bfe30384de9dfb02f42314efb835621e277cc38115fd2d5e5ab853f16bd3b2e2a4854f1d9532d62da839d19693bde5a784a316c13bbe2a4854d09720ed24fac9f51dde193477183fb07fa3bca771c5490a96362c7714d598c460d4c3d181f51ab11efe3dd87bf00f53bd63db87b900f53bce5b0853f16b53bc621283f307653b7601d8edc9ddf171c32889f50c523bbc5af83fb0a7e2d5a777c5490a9618ac3d28b1c9dbf017438383a49d2f0fcc743c0e9085212225a2c5490a960194031857893eb0ce474b89f50c9a18ac2a4854b163a0a2449c893711e624ec30d85d506a216ac7438cf0963b2c741c08b0293eb27d476f8b449ddb07d446e4b4586a22d12775c0e909013ba610f81e49dcf10b4772c0e909113b8e77185789b27364c7708ee3844a2c7e58f8381160d3b862a4854b0af127d619c8edf168a0d5c4fa4edf867219641b64e978b2e3a5c49f4edd81f2022467f4edb8a92152c660c07700ea15e25d0c4bb1c212a7607584869537010c54d8b968d0b1a142764a9b808e01145db8ba10ad62a6a0e1c1c305652a6e0228ba1008e2edc54e8a9b1db6080401481c31daa330409d4e4982b6392276dc04504362e8276cc0f702353b5e1c583b49dab136c3064ed397560e045d74ed18d821a840874cc180ee01d4660421984320802767c0f702ae04ea766c1bb03c13b2e11081e49d930abc11c83149d8f366c2b64ec58442157a4d3c47708e6269a761c5c904ed3b0607380eb08713afe1ce8e989d7b187c6784ebb898a10c42614eb9892a18321e0c54307813a264548eb91d1222d42f188a30a2a22aa75cce89116a0a64431851911553ade2f182989d6b1d246804eb39b5633e46804eb185222c1a757c79f1d5b1d242f24eab80de04da754c3d109b93a2674488aa9d4f170c13a4ea58a0e195a665c54b19953a8e68c87ad19e13a862e68d009d3f0a5c1488c3a9d3b33c42c283029d370a441284daf9b5e0ec41c584dc9d33154c20c8e958e621d8a635c22103d122b61fb83b8914b22ac74488b50c7a3a5445986110c1e184c45288ad113a152445888a91d32143c28a85190a26228c43188a70bc60a6427b84951142130c3068325059614ec6354e998b5a325c2b7887f115e1d9414885cd19f53a5e334865e9d2b3a2445a86691d27020c4584d4d9a9a0e0a6fcc72f0dbe10646fc82509d230a441c14e8f88ee1792746c22f060534062d88d009d170d5c44f4e898a2e22a26dac60b16ba36d418d4c978b92325a743ce7d0f553a161548c9d05ae057408e4e838aba13123abc7570ef53a066418cf08f0712fc16f46e18dc21e0a73fc27904ea075c11b802e9cfb1d242f343298c260ca43224e7b864a19226f4c63f1bd139e630886429cef1db437b82ec99b3362466c4e7588fe12240728466826300a401181311c39382615e81d0999f0f5c1e98ccf1c1139ce09d8d89820604043064cc9810e03840604c7587861a7638b869c97b7128c0788112887f16342cd8438886f10fc2c98436886710cc21185a68d8f0374363847896bb0abc11c831a96b30ed41d885c1199126e6355812902f60302213c559084e0eca38fc67f0cef1a8408844658b2a169421d445f805200940bc442187f612220e6c1cd0745105638b86b48527117c23241af8bbe199a08ac07900e60a6a041c29301060a3c3c987728107020c2398e73010611041498dad07b2045424380eb01ca06b6624844d175504560418473189e31dc2268d891771020e1498dad1372104c23b85af1ce639d46278b5916ba06b40d7853b052e31ec2108c7d047a2dfc0188bbb0a02128425d84b90f262f6c63a865f07b210542e58c770bd2011c1c383df0efa1dec38f86770106027434786a30e321a0c08a83a30c2e07342aa4e758f2611fa739c07300f20a6c627853b07f2314a60ec0eb091126e64dc853d0a7610862108c1d00e601e41fc829b189d10866298c7b16c2108260ec793183a313c701c0e9090d30760738e668843039c31e82970536398c12d80790bc6108424449b9835e26e460e4bbb80ea380a5c0c129002607da4dccd89035614f429d8b811c762ee44dc8bba97032dfc5c089b981d60fe44dc4d8981c6399a60ecb79035614f429d8c4f18a60fe471d8bab01ca26e63c98486935f16342cd843a935b1c1c35447738ee6144c28d89ae8ee726e428a89ac852736241498773044e39ca3b9c2931b120a4432f85971b5a06ac0d6837f1ce6132431e853d0a7631a463d81610eb2307410182ff184e0ad416882c3036a18343b98bdb09ae1b245fc86ab0eed39ce1c0853d18bd399603c8071090d0a4e6c4838106fe06ac3c9847f05220a4c14782890cbe16742c68e651ce30fec2434e6580de03a47388e6500fe2dec5be887f0eb209ca738c0e5175e14ec3178bba9ccb03a420980b50d2e34a40508b7b0a7618bc5c04d898f2613246d68e6508fe398c209853b18a60fe42438071019603940748bab16f206ac0d6807f013e1a3c34586af0d2a02dc05a844d1892))) (q (ReplayFast.packedGroup 6 0x78438d855b0aa2128c1f88143008600cc02b802300562bdc57c8bdb074a1c4c3a0867f1cb609740548ccf099213c272dcb7501b2033461a8e599cb22e8a5edc023082602a45ba8417084230d238dc4a30286010c02b80ef01961c7a2b0c1cd0aa22f2c57c8af7022630c42518143008600cc02b8023056a077c5ed86a50e361e641d280cb082602ac06a8b74839b2be457b80b31866044c6188bcb0286010c01980570052079415a82ad17b61a943cc82d90032032c65f802905fa0792089c023003e0064014802b1caa157424b81e5055a1832059cbcb0286010c019805701de008c00f8019005200ac72d81cd186e02cc61883f71caa15747ae84a1092e079415a811309863aec352842516ea1e6406c8c34816713440a180430066015c077802300520e1c251856117b60ad40f2855107461c5438987210d5602cc33f456189a2010c02b80ef00461a7c35287210d561e64059c3c31e72032c22080b302f63e2a0e6ce5b039a00a42b08125005215bc100862f1b01396e1f183df186e396c61841cd97960734782cc371d0718bc314844e9cb700a42ae856183ca0ab431782d8839b050c07780290056396c35686a1039a30c472a855d0942079415a8112839b396c35686a1028615845ed8551056a079202bcaf715f2335c02b8c29041a307c1038029039a08023c6cc9b0251158625183871cb63c141d141cd80ae30a41088c0d0052081c0e6856f03c9073602b82ad05b1015e00f80190052008c0e68497040e2bdc57c8cd71796015c6198f99183e082460682c50c5e3a0c0f240579f1a2f9c3178c3709a218bc61b801f003200a401181cd092e128402d805715ee2be4278860d0e8204143508e4117f507367c68be700561e3461981cd056a0ab47c88bcb05ba395461885611c393e460e682ad01fb2bdc57c80fd0c191586268805b00ae2f6c25186a90e6a13c20f8c023195907363c68c331f1a2f9c02d8207005200ac57b8af90c5e30dc26881cd0aa215bc1008c1f0412303472a8c31070e335c5e584a307461c5439086ab078e07c472d41cd9f1a2f9c103802900562bdc57c81e5181a082460f82010ac2335c5e58f95070e016c26883c70e461a8438981cc9e8b0f1c7a283a29c3b3e4461b478d9f1a2f9c02d8057040e0064014802b15ee2be41f8862f1f32335c61b8c1f179608246068e551862128c70e878d056a2f6c35487351f2e13c270ecf8d0046007c00c8029005638741eb4f9b8c5630ea7ccc56b04013b4676881b09f2f3e342678be6839b016c02b8bdb094607327cacc3107ee0ed27c9c3f107ad3e463168c3a9f1f10c40544f8d95ee2be46c44f8b81862e8a7c4c38b07d60ec27c3c42909013e161fa85009f07036420b809e9f03020404f4f3187c20f0a37dc14502fa34ac09546b38df61aca790c1431e623c827bfc59308cd3df603f8f7b819a02da7bcc0ff02753dde04380e101513dd6220845518660e1c7b9c4d3078519962f186648f0b02243c24f7181f21dd27b7c019003e01ea7b6c1bf05653dae00b801d00f50b16162860c9ed301bc03882c305fd3d9e006809e9ecb10c425c83b09ec7011c1c38d969ec30b140f2411f823e0b1c3064f5f83123c1a69cc2d11a7139060a58e40811b0b44661408b811602342d34f5d8aba0eca7adc4491eb3063405b4e5587ee3952766c2810169085610a8ecc9eaf064470f471f80661c7a7aac033029e0fa438f4f53833a36527a8c269052d1a9e07c86a69e9f21b47a6c8710a5a21f27a5c0e119593d2622884570b4d3d1e1fc84889e8b1c4c3914f438bc6199a3bfc321069a1dfa7a0c351045e196a79fc61f06ae0bc46428cf09e7b0cec2174f3b871e0eda22cc45908b6169a79cc4d10255095607982bd021d093e127858104a934b60d88d2d09d938ce0a280f502fa34ac094477582be38ca039c0730ee93cde24a84f709893cc6705811099b706c466d8110994f03ac6534f1d806e0f9c3cc4f1387e6109425f83b09547021405a49f58b8e27d432b8f1d00462a8c7988f13022e142a799c27104ee039c0544f318b4215242a78f29015201c407381e504e13c4e2e389f50ca618247898f1d1546008c2a4854b01523cb60398f2b80e215e2789cf2b1e512a8e2e389f50ca6195c79885a1154609c47968eca954718ac55140a181aa0282541ca830a7e2a12551c60905b23ca42168aa3118a18a47894f318b8e27d432b85070ca6167c30485490a9618ac76d812305ae07742bc83fb07ee10e41318f169e3b171c4fa86571e66141c78e8edb02393c762e389f50ca63ccc7988f2d0b423c742a48f290492029467f4f318b423c741388277014a33fc0318f309e67171c4fa86570a92153479983f7190d3cd60478cfe9e67171c4fa86530cae3ccc2854ad1819e2ad2567cad10a7e2b3a794c5a11e513cce30385490a9618ac31484c51e6608842bc807305363c5a799c60905ae3b6c08d4f3180be0a6a789cf1306fa3cbe58c853f16352a8e131862b153f2a7c56a8b0f057e2a8a54cc0cf15313cb63048f2b8c560b62794c2771e2a09d2793c4bb154d3c9615d814d021d3c8e0a18f2181e204a278fc2bf1c313c7601e803904ed3c6e06a8f198102027278bcf17161e0dfc5794f1786fa0e0457b4f158a92153c7144c87990e0eca553c15701ee047254fcf15154e0ae454f4f158576) (q (ReplayFast.packedGroup 6 0x3e9e05e8292827303dc09c4fa58c3e320c6508cf10b0a17f27d1c5b30c1e15527c6c5d31f193e860eb81c69f3f37d45ae4d6783ea359c3d14f9d8b9e0cb41488f3e9f370cb4145822b1af93e6619282311aca32242fe4f97864a19143cb8ca106a2187c2fe85850dd53e562e48ec31c5209d26fac025005205ca375c6eb19e10ca61948c891be93a3615183271d1938962a58e249bc318fc6f04dbd8b5a36f27aac5ad1ea9378e2e08de29f230fe47294ba383162e8a1ccc14b0731336e0a58cda9ec70f7c7b14055828e015208fc15d023d361e31f8d868727013c1c94ce78c3e339a78ec3211e393e362d68c1e8f1b06443c64f4186463d0237dc0f50df504b60a2812c826301a40984ddf81ee377a716c5831c591ba62e986e89d7b173c75e4255829a09527adc0d31eb53ce60a48f389e3f082478f4f8b8296044271dc0cd1c7538261088e088d0f1514343439f84420e7a213c3fb084d15a61f885688e5b0cdc396468d881a1a327b0c21f1ec11a9e0af86a69ebb0fdc7ae4f7584363e6270cc2091c313ca62c78f288783175c1e04e17843a385a4c9c5ad13251dde0a187769e97085c100475d80761d72450ce8911413c2e0438f4a9537010454d4ed787d63b5a777c0e11e153a961fa8eee9d4717147524da587d636921c8c3ed0721337e1f58cde99cf0d847518ce69ecb0c841478f1c9eaf0cbc1478d5d1cc136f66de8ebc9bf30ab46fc4f558dd63af2790c1df1b8e10c47614f1d869a35343bf4f138676194a690c57b0b0238aa111c2231a413c4610e81e09e0b1e1c37882e889df057473544eb89d601642774ebb81d202ba741c4b70c190e7e2ae81e4801700dc38c868300160e7a72dc0e70d3539660718d949ca701bc2434e3f81d210b471f4e518b1a16741384e4b81ca0312653c225194d025604b80950b4d387621284b91f1115a62b4845307a909e607482789bf30aac0174dbf8376392a6c0c63f1b7d325615582ad081d30ce2008418986333e42f44c1f851e179a5fdc54d0a96181c26e8bcb87da0f525d1c0cf0d320d6c05c478d9eae03d43c64b758ba60a1257cc5430b9a1dba55ac5bf0cad1cb666285950cad1c6e0ec81c68df333fc1c5860d055e00ba359c54d0a920ed234dc08919591a3605282370131121611884848ac3073c60642f981e23c820e6c3e5070e110c7b940578286394200cc1cd15ee2be400c814319ae2f2a02ac2f90d6604a200cc05518520064092807100ae03bc0118af715f2086c1108d81181a335c6678bcb17f60af417c86f90d5626e409481911745015602a8e1c892701fc2494055899e01522acc5c11929124e066809e89230e1c798410788863cc202ac10701de05f478386ad0d621a8439284931746124461a856100aa1a347ba855918611a3600c8071004603122b0c491186a010c0a280ef02fa3c1c358849317461ab4350801900ae156461880370f320f7c61984551cc9156661c801900f200ac2128f1307622f2c2508e408923010c0a280ef02fa3c1c35886ad1a52006403c80570056037437d853f186e30e42788c311eca12e45ba8491076113c601b83e50f31124e0778085019e05140be8ab51c62145437d40fd8d1a027a07dc3ef00f5006600c80fb01f909360188145049912462098f8088070fb422a83d287131e643a284f286bf104c2854279885202a2126c0dd0a7a010c0c482418f321b140d8416b81d23c42096c17d036104162508e468167020406c8d3b1f0500665e5814b020a2f2c015801909423a0c61b84a3186230e41fb843107610066782812d186204142788bcb00ae03bc00c8f551d2e30d200cc0b309ce0064082412d979602cc077811109ce1a9408284f100ae3c7400ccf9b01962f2c6068023003e00640148c2905be0af445f80a9092e3aea082cbcb15ee2be408281431b122f9a082cb7501aa2dd434d80ef1796044435286910d3e1adc35584f10166303401980570046007c00c802900562bd457b8af90e3e0f7413c84130ac23d541f383e3186230cc1d883b3092e15646c4860d17ce04145fd8f990102307c04e81b5049a090400a8403083237e4396870307121244249812b025a0d7c0b5456197962dd434d8279082613c407780570e3e0f74088869f0d5600ac61b856118620ec425c8c388ac32bdc57c83df186636242b08be684f303bc08886a50d222bdc57c82788d3713c45e5803300ae00ac57b8af909423a0c61b814f094630c461c83f70762104c2128c3501b20fa433f8d2904f3027c0408e52822710941d8410797f6041c082811284df09bc2ca827889e300a4023804518663e6460f40b3816607367c68be682272bdc57c860c81672f2c077802315ee2be40598c33022630c40e683e5186a13c472c814307ce30dc00c80ef07ca30d42788cbf0e361ac434d805515ee2be45ed84411eae394e5fd8ccf820e394a5edc3f1090d0e6603f839889e306241f28c3500aa050c07280e917462dd403f83990d821a5c35681b1016e146c7af439980aa34a4350809f073204420e6c0b318662f2c0a180430066015c0e684f1019619c435585618c5e1582278c143008600cc02b8019197e1c6c35884f10f311c6e0b0856181de04940c48f5f0252132465d8d8089e30fc406e80cf186a2e8c1d2c455090d073657c8af7016630cc0898c31179600a461b81cd0ac2) (ReplayFast.packedGroup 6 0x1e063118e228387152c1e885e10f0218342b68d8903850a0e1bd828299f316c468046798b6219e474d4c918c7219143cf87971ffa33e2183c231060d1bf607484208bdf1bf42f785f5192117be67885ef0df93af61b08ebc9f9716b43224f5786ba338c0fa8d4f05051dc611081e28ceb08ac14587708baf175c33a4deb86a63d5a687c3351f920aa46f58d0f192e3f2a839c089005d41c681888fc9dfb00f401d82da89df11f477e42dd85ae13bc16e49538522254a837c4770b5e40125d7cbaf030a2fca004c00903a141b60228d24a01b17248064fe187e20f522dbc5410b6d3ad61b387888b6f16dc3c743639d6a1eaa183c363060d33e61188ff48953123c1ce84a885db0bb41dd8fe0996333e4658506b89d2314a834c5ab064a3594833c79f0e92402a832c3cf1d8d418e2d68e78a0c30f34272505f8f3e1d247c6505d87de0f5a82dc673196133e667c9004a0b319a43c95057897210fa82ac49509ee137a829c2f11ead414633480829a4b08246924b818d5e1b545c0504f80fe02d2826c2671cb5412e6c48136a093314c5e884a31889411e19c842e98bb0de462e4e018f2a0e747005045804601bc08d5043802a1af40b34fa39f4635146dd4d3d8e921c0a342cd3d00061a127ebc323113537c61928df0991332246aa4df18dfe19cc6f885fc875317041d44f61864a3f5a098c061026137b630a8dec8bab186c2ea47958c2a1e52515c5ad145537de2db8df6837f06fc7b05041997e01ec0248292850f186c14346f9809e1be23b0c5b71bee073c3b0501ba036038c0d44e23854e388c671503f8462162c671503d84621dc281dc3f9090140e61198ec29b3f0dac331441d9b3e107281bc5bf200519e633e83028803100433c50358ba211cc2f24e3781e238da819c231060540be817898aa0630c944a8502f8f0e277a321cd450c8540b611981fea0570c8446643b387160eca814c4730bd13c4e23b85af0bd134f60a48d3c9d4f166c21e478383be1e0c6e34a2388e611dc5114e9d86da069a3c3c5c71e251e061e884e484cb0a9c1b08e9c84af095c13285a6890b176c242464b846a3a9a1dbc50b076d15f6247857c8b07192c181457d8f0e15f42c187810c8540962c69024a04f16b43215025935e10f41f98486a0470f341ca5021845e339a711c1f50e021bcc174413f9b1204fa3c4c5cf1b791e1e31987870f121e9c3ce8e229bd30cdc6f44d7d8b560a346fb86dd8dba35f2715c3650bb608c47154ff5880e3fd27dac59d04e9388e71186428bab17542b3474d8a5225822bfc74d0ce615fc7da501f92060e7449b501d85921832809c3f308b93776115828b1bb93e5e6508e8c97d31444637413982ae04e25d2c3d10bc23b1a523c35b1c59263e5f48185174926367cb88908ee3150c2ec81f50ee114d629a8a4692e325c44c6828b138525f64c7897c9f2f0cc449e45878c6a161a74ecd211f2d3a0631c86ff202538b62ed8cf08f033a043cb45ff865a1e022c3c5870bfe1e2468c87a91d39161e2c38e2ca03706a40d2808f018940660c68bb0a02f31b463284a317b11bae2dd83310dd540561f884e298c331841c08c54931f0c94191898e9ff72ec40cb8bf4863b3fec18e50138bf61e1a808c3311b9d403e204843892e30a4414789709c1b03c40a18e0c8e5b02547f147098dde1c221dbc337156a3cf419b872d0552195c1b48595076d40367ee843c987b11cc61e500b851e2732804c3f5077119e633c8c32a00f16fc2af5005851e174c2f45003807e00f42af5001837609ca6e7c3531b9d3ffe19788ce9ffb32842fd4ffb846a0d1a2fdc5870bf60c0a7fcc35311413fde3118562991332246d54ff58bba1d4a7f9c04d009e15b236bc1f70dae1ac2748c98b051626fa20dc405083534466d58d111d213fc605b8fef9a6206c207ec08101aa03f27f6c0f3021d383670681289da303cc0a58ed09fd700cc01b84a89d230cc47484fe999ae04827e0c6150b5e3f043ca4e958c2a351c3ca4e019d2a38027f3c39d18851c163828306875300b41d48fb09fcb02240bc4fe3999e05e23abc7570bc91b9e2e98eb48acb0a0c37385649fc304942724d4d84620a3c6a683029f430aac7d04fdf87ea0ec2282c48f080e14127d0c2331f413f762c985a504ed3f6e01e803904dd3f6623183ff0ea53f4e7e9855e9faf0c8c44c4fd5831a2e927e9c3f7076128ae2d785ab14553f46204843a8157039c0554a07940e0a3c4d14fcf86fa2e2e0c4818d17153f360c4818d17113f2e0ae8e449f9308d41548335063536e619a8db89f8f06345c34fc5891e10142824fc3811602a2799cf33011209da7e0c7570bcd3efe344875a9a27039c05743b79a260c6a1c6c38d076d34161fa83b4939b174c2f3499b804e3412394c8cf065a226a23cc05d0e5211e24aac9cd12aa266a2b0c32d0ac13ef6074869a8e671ccc3bc4fbb844a0a724e6c291051627327dcc097011210ea7dbcccf02e53ed6247850492eb012c02481a892af03ac14e4955851e25d21aac95706a60d544aa495792ae0d644d142538b62094a7d9c027093d3ec62af8ec503c13ebe6288bcf0946310a7d6c3571d79344e6fa8d129a033404742c76f0ef1344e1548e8501f2327468982d89d0b0aa474281e300ea087c08e82d89f5708c415381f50deb0ba41418ce10de93ea62ec828f1acd)))) (q (q (ReplayFast.packedGroup 6 0x4c56681830c8606d455480f705021dd45a54281969203740a98d2f077d004e3218b49036a2aa401d80f91ee22d2c0a98393077e1cfc34a86ab0026012c79a8cff152e01f47ad4013850206d455480f90c0e2aec26f80131e0d190e29e8b488027211c4b0821d12f2004c54043bf969206d455483e909e61b341c980f715750e4e0da8aa90076165c2cf854b0a9a132436684cb15762d1c025813907b6190c67f4281836a2aa401d8189031a2aec54b804b1e6908762a7854d007241ca0dac3bf021618240da82db07260a020dac3bf162a3c0c0da8acd01e60efc58a814d043a043c35286cf02160e4c56d854b0a9e3d2c14b8aed047a3862349c08101ae027210ec3bf162a0af47658ada836b0efc58a814d021606d406d80d5019e2bf45408a97072600e482680491e6a2a7c55d86cd031238da0dac3bf162a0534019854b0a9e0df41c08b2715fa08748268f4b15b62a0457682bd036a0a5c11e869320d926862da8e9883ef03cc0fb475d857e043a366c4c90a96153426784d3169641745a343bf8c562d3a1c9c609043a0b6478a41fb84ce0a5a053c087014d07de0a5810e80272a5c066809b008205ec00981f713a6066c55d80f1028a2aa41c986990daa07ec4d08aec872701fc2a5854d1eb63dec5a48441089a2f2c5a341fb80621b340fd875d162907ee35786090c02152c10682e303f61a0c09783dd09920efc1c98b4693a703bc56680f301ea2aa455d803b0096360a3aec08d164e1d746618adb056a092c70c49a194c22694140cf03162907de54b8b41050201fc066817b13e61a6436a80130a96153c1028aed13422aec07a80f105ca2b3455481f7041a082458a875d15b5268654b8b41050203bc04d804b13422b346c180f300762aa24d0c04b1682165c33381e313420d5c40249a190a60d441ab89a08503152c2a7828113a527ce2a5854f1d9a274e1028aec91ef033c06d8a8e853b05f40bf8a8883c7078c14e866a83c7274c0f1429d91ee078e14e81e313e60ddc57949f386f2078e0f188e6933f173471341e383c6267c4e9c29d0a92152c83d49a58a96153c7a541e383c619aa4cfc29d03c619ac58f49798076153c2a6808f01f200ba394c30d0681078e0f188f7053a2c7c326872891ef27d43724729853a2c72372d0811f75078e37288f70e522c8c4cf89a5144227d414e860912f2078c16b497993a625e46aa870313e21d2475049a58dca1ca4591899f13ea0a744d28a68933f0a7458789f305e20a744cf89a58c12168418d8b0f134a152c77e82d705b2214c6558a6c93e728845378ab9053a2c3c4d285490a96153c1b7817b0336067c5648f17152202147a580cf15ce02d434c86cd154227b44f989d31e2a183c56c8c891c312a8630485490a9e3bf416b82d91c2e41f2537c29d161e152c2a782e3040a2b9a510c29d05e22c3a4d2c04b009a2a82394c9a5144227d43944a219ffe25424d2c7eb0c121b942d089a5063628843209070944318242d086e5134a0c6c14e82d714de28844fa81e383c63c5a4d2c9a514df3f5c4fa9030934b0a743048efd0b42269418a885306e529b66ef8aa091ef152c4a546e58a96153c10286e506da2bac0fa88f714de27d44cb828b052e2bea47bc54b0a9e0814372836d15d615240fa8a6d1f3223da372c54b15c2152c2a78205053a2b8c17886090b422bc418d831f0a92252c4a288cf0bb20cd419b889b12a2352c56186e495e3152c2a78205053a2bc45718aeb061a0df45734af18a962b860fa894a95432ae41718ae691ef23dc0fa89a486bb188c2ec835d1f5529ce03b807905fd29a647385491136233c6ab894494cf15242a68ef094cb05747fe4a618a96153c10c499195022a142518a7290a705b40b78cfe8eb32a84580429da10a42041138a670c561d644c8829d1d611d661138edb05fe0ad4842854b14ca299c2e685491b160fec1ee8a6110aa214c315862f0a9e080411e89f514d22d845788b5b20fe037c0a9837f1a4a2cf43ac8ae0a10b18ac3178ef30a92152c1fd8d8a9def039c562cf6b1959078e2a4854f03c529de56e8a77082e2b6a561c6731ac9028669480a0956729f4593841716612ac677b8ab095172acc0c28a8a94eb2b0c562824714e90a56035806705292b4e108821315a52a561cb84c495232a441be8a949abb35746b24643817e118a2a9c6430aa53c16782877aa1070a8c3444aa19542128c57e4a8795c22c1c1238a86a10315242a58f2c9fc3152c2a68fe0a0ff183c713507d81ee360a10ec5490a9e09840f1c21d03c541ee31883fd0f493cd607f8f3496272c4c1c08afa9e5715242a58f2aa0f30fe42434d7d845635f2691c3f91a4541de29e8c7c98ff31fc29f8c7c863b0c7418b507585160a444094ffd85a20bfa7bfc58d1efd31de5dc844d18ed3fce2f1840908cd3fc602f806509113d5e3d38f058ce636ea73bc5df1fe533b61f78e4909b200ac1e94cbd997a14742948a52997b293428b8a489917187c1ab8d508edb012c02784e48bab32f405b42ed8c3607d468683670f561ea43b586f305da17523b3c07f1fe11bde1bf837918c519ee17181fa81f7013c07d45d78bba0a9c1a5862503ea175c3b3876d0dfe19ec37b8ce319da322a711c19b1cdd3406150861905e23c122b3ce770acd18862ec8f568bdf176c2f743d787da0f5a2ebc6210bad) (q (ReplayFast.packedGroup 6 0x1eee1a08fda8f6730ec5bc824b18251e061a587808f1341d414787f48dd708c4310465b8c2e37ba1b1c06b206e01b42bc83630b4b19a46d643638fce099640690370fb21bac1b1823106b6176c033806b053609947ed831f0cb61de46738039007a20342e382730b4a206c2d5900508d2207c01c803f0b8a10e2132c3630dd6206c40690370bb609943c487790f661ff440c88248f6716ac805478986c61bac2ed8c831e822b821b1c6eb103620342ed87b314f21e243fc881d06c634323d9c6eb10360a3c033806b053620342ed803d0f663f6c66a831f0f961eea3d9c7b3101a40dc3dd87d91aa61baa40dc84d0a2e213a40cc323204120462d5835b0bb6307c67b8d0a901b09943f148039a7e06c23fbc2bd17a11f2e79f881c8dd71bac3e58265102a204c2e787890fea200c19b87f69007099440a86eb0f121fd440985cf0f9600ec01e8c9d0fef201481088068f13019c035833b0f111f2e033803b007a01ac18f8c9d100e0c8c3fa878985363f6a375c8131006099440a90371022019c01e806b05361bac3fa81cf065a0a446098c0d0c9a3042375c06700d60a6c13288150b9e00e401e85c719aa3f6c1398807063e08a4673880486cb17242d68039007a00fc1378fdd051210e42348c31204d099637588410f96206c1328365100e20141b0878886cb0d94375c8410f96206c3fd86eb103220343fb481b8c22183c36e883e90330994375828d0b5a173c67d8daa901b3ad413246eb84ca1f2c3fd88410b9e203440287f50c22187c1ab86ea8ff7019c01c803d00d6172411a829b04e51f2e40d835b0f962104132881914de0aa46af8efd063e0bbc417861110422bac3fd482f84ca173c7aa8d110fed206640c861304ca1e243e0481b84ca2024420880d1b321e5c6418fad10091f2e420826506ca202440688071b321e5c641884286cb21041328365105e20743088eb486cb0d9442087cb04ca173c3088dbd0f81206642082651032206c30887888bdf0d942f748439d7a2012420c03f00763cdc42147cf88ee31f2132c265108200ec01f8f37108a21222f7c2310bdd099613288268afb07d4645426584ca1f3c1ab861f0c2201a4033806b00da15f415087be84cb09943e2861f0c2200ec01e8c9d063e191c3cb8c83148e204a132c61104c9207e4118477103d2bbe42b86dd10692bb626c850095d70d5c1488c851f59099630f832504c92b863ff8fad0fed2b6e2e785e6959b01a4033806b00da1efa561c03d007e3712425c66d1a8a3232422c5291099210e42588450a2e210a425c51d0a52212a555caab08792b062a08d348b5316a42d985ad2006215a3d7cabb0f5d2afe2d68648957b0c948154abb83561f4a555c409090d29e619b8d5e904b209481b882894df0cd46af4a6d80fe0334321904e9373185465a46dd8b82400a193cdf7064e1b7238bc38700ba3d8c38b84a11c8e0f0a1f5c0e513710ece1f583b2874b03941f683a493730fb422a848284ab382471e82548ebb034c27846c98c7618fc1a0455389621832084c51711e1030612d8db2814f16d475f40518aa6014447b8f0e80a3154c06e80cb14f229bc0538049010e26945988aef00a21b2408480c106ea2d0a364c54f0a92385c56e8edd15563c7c11e8e5a821329e42a98a6f009200e40438cff0196181c3048109044a00e4303854b0a9a29b47c98cbf02be137a028c0dd14f2153c2a985491c2e2b7453789a515de012401c808719fe03bc05380510196168430486c90d9e1a943ae8abf13722aec1718b43163218ac7a980c50f260c6c1b6475d966200e40f1875d15552aee02880cb05ca26e255cc4550a9615345e54a7991ee154a060c19f018123de1fd8978908f0e1c1e146d78dae04a22a9c0db01ba23dc53c8aff010e05ac5814013908e004c2a98ea5163a18b45b14aa981aa39047028f809523089403d4a6787c21e62423c0130aa615241fa88468aa72aa42a980131522299c2a48f09126d2aa60098a9114ce15242a683f7190e3c2449e4aa181c63d4a54cc17b1b192a5e33f8d291f01078e02581e29523004c1fb8ee1044e089458e4a8f9df22c6253cc0db01aa29e2544c15302a22c6a540cb2d06fa2c5a537c0dd153129b62cb859f08ba3bba534c22719a5288616a8eca93e7050c71b45538c1e16cc2a949d393a6132c2678abc93a72d442698ac0843b012c07f821c92f31524423c54b0f491b36326850c8c8738e404e43d79cca15e2140c42d0a21078e07b8cfe836b10b475d4013969a06d4554828100263dc41eb40138026078c54084eb81d210b405789f50a1d078e5668281002606d4554808109d60fe40af84bb0a0213240c18b4f0c5a2c540a881b5155212ec793850d157619a4718851703c513ae14083d78a762d2a1c9c04912f10a061408013036a2aa401d860707260f5c26f876d17f613740ab80f7079633fc27585070c863cac7b5464380e21082275c2810c0e004c1c983d709ba2fec22a8a970eda06d4554803b09be03dc67f807d088213242508b4b0a1e10b454080cd09d61a647ac44eb8e8613aa1ebcb4b077e2d1c2658924877f152c2a683d687270a040da8aa90c0e2a9c55d84df0d9a2492140c013036a2aa425d82811502057c1fc850109923dc456680d50df63c9c55d4281885a142a009cb490c8603740098acd05022aec36686fa8503) (ReplayFast.packedGroup 6 0xaca54bc5151231292e4a28a0d8ade252a505c04d043601ea4f6c3b320260ee24e1cccf0c1a26ce6d48178930f326428549658ba617442e689b28e9b185430c89ec8a6b1d3429a89648e9b14c43a64985938611b44d8498388ee11ac48a49699276240c236891292c70aac3b8495f88da261a05cc0b9141a11cc505451f92be149428f85191495257e4af89690a26258a4afc51d0a2e257a4c0c53d0a7631ea1e0c981130a0f044c14a918972402253cc07900ea1402537cc1718ae0af45eb4a678c1a13041cb8012939b19a464c448794e63994243806f05fd0c5e158816d062d217e49f894f08ee242a398c48f080a0e746f6885f0ec614e4398841890bf0e746598dec8fc71f8c690885d8f2e39ea42dc0771b992166110822705b50b3e16781e08e3708cc38d43b587ee0e3e1c783b490af02040b341ff85ae0aac0ff46d781b23e02007c5490c1900361058b810d3202d4006800f0dad214e0af84bd1f09214607a84cf0bf9213e0668fef0ff121361b681a48aaf150415f82b71f7e155a382c3b31e76402426e45058e0a1412423c34d108d21262fa8fca908f0c946484649864a1922422cc9b1ef919262d690670c91210e14689cc9083046c01481e0907f00c401a803700662f1c5b58431178920f610f82fe8f170c941a88cf10f4e1bfc33986470bea1e2a41cc34d1a9910760188037080a16bc20e88388db73d0436d87ec90770a247134839891e3faa349c5c3046a0cd47e481df1a1e3cca001c00d0006034c6ea80b6840b0b8c706420381ae082c69d869283c7080c1028079005a0f5200bc01703c520de00b8d22906b005c42940fb802e03ea419c017208120c600b8de8905f005c64a4829802e37e2111c01704451be600b86f8904f005c73f4825802e36da411c0171b69208600b8e24903f005c64f481d802e378240dc0171b09206600b8d86902f005c6c14751802e1d42207c017081d102e00b840a892f005c24b4815802e33fa409c017198d203e00b8cbe805f005c017407b802e01ea406c63f02e9202e5be8247183504fe3038603027d202600b83f91a35201e0a381288b7316e465847d9808e1f62402c15f1cd51fc62d587f08ebb01043ae480187f63b82193c22f064d13be20484ee8953185425447ff8b6a38022bfc6110afd002e0a1800a8ffb03cc79240c381ca030a3fdc3df108d120e15484828ff3033482747f58b3640923f9c5cd1acd1fc62e68c1e8d671acc5ac47618c2e1d823f7c6371fe91fb62d88e9a8fcf0d4c7d447e386ae3e9200dc0371ec500467ad853d1a6216a2005c0f1021d001620b800b0d1e027c002801100351f7e1318e5a8fb3037453347d3882e12aa3e5c18f031a2ed23e4c33915691f162e28cca89c3125427044c3892a13dc26147c1873a31ca270c04f009613dc27047bb82be39b23dbc0ff1d5636523d7c085019e060c34f86a10d2a1adc3608e1f02d214542d4443b887a10ec1f9878981ca121a3b6c4d30df5154e0af85531cd51c2e2bb8ed68dbb00c454b45fd82fa04aa2f9c32f066222022d4c18d036109e613c816b098d030e22a80c28b1312546a444ab81aa3e02253c027005605e2241c33505ad0d961c08c5c814b172411b80a504e50d8e00b860b0eda408c017435982b2412a14ac19b1b1d09960a4812a817311dc2368a0e80db0cdc64e406b895617cc25340698e9632842c44067802e2a4201fc017194d00f600b804b1a8500ee06984450171006e01b841707ca365a00bc7b70036005c01f803b00ce0a3c01e88271b8e3e6442b4067869a006c19282310b52019c324403b80761f12033c0170f2e1e84650870d06060e0c14f82ef1df900ee132803b0fcd00f683a87890ffd00ee00b803b007a327419a806700d241d43fa406980ce005c01d803d193a0cd4147828b0ffd019e3d7806700da3adc00b8369090e00ec01e8c9d00d60cd414a80691dea1f043e487d30fbe00e61a98c3c80370d8c3f14017802e2b3400d8359106a00e43ff8d5315dd0d6600d8017159a0d8c1948837007220046a986dd10b100e6033806b05360d8c3fd87ba8037005c01c8acd06c62054409880b1012184c2e88eb30fea1fec1a08364802f00e400b880b1076174c1b1883d0b722b34730828f0f3e1d242f484771071005e00b881308da17441b188150b722b3475785b91cbd005e3ef806700da00e42098483002e031400d803d00d611b41ac8b9f03fe302c14d827d181d0d661ac8067007601ac14d828f17990d66566806700d60af41ac829b051e30b21acc06700d60a6c147862b189d00e601c826510ba0d8c42f8817159a0ca682f8e6080730ca401c87ed0356203a194c359051e0ca201cc32906b20d8c01c828f102900e619483590512178c5668039007a184c2d682990cce0d243e5828f100e203c3c4832f1cc237c43cb877b194217f4114858504e61724747880886531c2c1b1885b10260d6456690750ffe2b0c42b85b3065220c475b8abb0fe10d66566836300d2019c035829b06b2205442d87d905fe20a4178835318560da47b288328fb30d641b187f3035621421accacd065e0d642d68e610f421c34385838305e21f2c3f781ab10451f2e2f18299100a0ca440e470b8bc60d243334359959a0cbc30988130f963c74385883106b23adc3f847cb959a0bc4413470b87063574385905b15dd))) (q (ReplayFast.packedGroup 6 0x40cc381876b0e92210c4af83c0981b269c6274c0b87022f525b4cb6905670e045d7402180f63dbc2bc80210566003a5fec57300f5081614b847f02f6229c102828d0bad2fee2878beb91fe31f25e6c2c91b4d2f0621c850e8d670fe428044658812142221bc43708ca10241fa86b3071611725d3c14717812d665fe8bcd16b22e9a206c0c5034502662068098957b0d1c7448dd1157a0a3c5f08be783122f9a21ac58f0b3e10d25f0c5f311320cb44664bdd9afe199a5ebc4ad13852f2e304853493af3b2418b89d6978f0c341a14b8188fe23fc14b8b80975b18f46678bad0e592f1641482d897830b8c0064b2780862c9a100c02d04012e360c48b8c84b309a412c4bbf8b1a16742cb901d04e52ede2a982cb17352ed6112896a913b22dc463889d11723e644664abd90f62194829886684ef2ed413b4a1390d611dc43949bd851e218a4ddcabd14260cbc45c49b191fe2e023b9c773136226ec29389bc962f163c2d08276946f2c5c68e4a2984b609ac2d34a23944628dc511846d14512ed60af8cd71c9a154a5d6c36902e52e7e04480f902f1164e2c98dd2930716347da496986d206a247fc969130611cc47f43d987de0f6258fc15b163d2e6e0af8d1c972303b47b54a1b82b63de250bcbcd185a0af460746138b5a3abc3098fca9427285c509852714350986130829696db00cc01b803116d92c9e0238b2692af39944ab4b4b81b62d2a5bbc04316ed2e0e0c68b8297032e0462c837f1859254e14789528bdb036c2f64b8d83062f725a1c14b16852e16185860c97030df41c08c3496ef01140208b8496d72eb40c38b8896d32eac600819117dd2d965d5818517dd2d862c68599058a157a5adc07f1eb52d6607987af03ed08161028bcc92d701244b5489598022de43e98c44809b013403d4181830222540c5818717052d3e7a1866a840b30b45f5820518412d365d58e3b16f12d2e06a80dd16ed2d2606a80dd019e2da25a3cbb9030a2fe25a1c151028a2efa5a0c04901c201ea2f6c0cf01ba2e9a2f5c0d5019e2d922bdc5ed0af617aa4b7c291051e25ba598c3f707160ecc2b783d495572aac24449a985120dfc22749a78702317a4c2c9a7130a26a2596c4291eb92c9e0208b908c87190c7be4b23828a054c5e04b1f8c7a39ca580c0e51601147628e851312692c6e3bb8e0b00ad02ce1f280b29633163c2cf8438962f0b2c2a9446b81b219c434186950d1e3df4235809e961f12f45534a39859a1832507c4bf023902ae13180aa837706ec66e42bf85760afc60a413f9daa04fa4fcc4d11e7210541e449d79bae00ba474ce1511720c8c440489597c206145cd4181830205fc0be8b8c801b09f4006450591e62474455892d122608c4282480b90e6020c43c471f93f21c7c17889d68f6714f45bf471f9472283c4d8878113f105360a6871e8dcf2eac2228c488cfb11242218bb68baf22343738895110622142eb887e838f071c40d400587ca0012122c7b3048a202a310cbbb0a010a0e49d82830b6f245428a893085072c3c1d585b70f0e24ec4718669129e23a430f82ab053e22c411885db1c560a0c0fa8947174a147449345b7927619f41d5863911c6225c4988d55045e0c8c3818517129e1e4c48a88b1080e0a2c2db8621128215bc4a348278a3224c2373c793111119f61d58b0f0cd2238c44b86e7129d09761d58b0f04ba209c33e88e3112e1b9e6aa8d190f5a23a236dc2c90dcd19f6413825d03920eac36d825d104e07241d5867d1122145c44746db8b9e220c11783230db5209e12e882711ba258e28b88da904f097441388f590be24ea474c61f1c5a22c242fc5171261209e12e83ab03be3af43d58d470e92209c49b8517125d209e0e485ab0aaa402c452440b8a2e248a12ec25d11ce102c33cc6690f0d102e12e88e303920eac587829f110608bc191867884bb0b240e483ab04ba102c33486e79952258a205c94f0cfa226a12ec25d0f0e19a442f890b129e077c4a285ab0a820eac49a8405116a0f3e31c82310dcd09763c38669129e24fc2e38935055a1fac155840b05920eac3048605116a08c43f38a97129617846658ec704ae09741e788268dcf174c74290048cfb08bc1918d550cfa1fb21d5c2a9075623ec47986e70cd223f415481088dcf0aa447986e7055223c4479851711f90eae1548b0f11a20eac47e88e90f561d2447a42838f521bcc3d58ce105060ba247ac8f91f1a2282474c61f1c5a22821d5c2a911e60eac47588a111f216b423990050ef61cac339876520c636ec44288ed11ea371c64b8397186623a2373c08311f10eae15488f905520eac44287650f3e1b9c45043ab8bc60aa43e3882f0c0a2c5c307861111ea23b46e385c3075608dc4144b1791422c5614785d31c4d2c3e1548b0f1ff22342587c34b069a227a581c8d511b2149c46d48a7915222ac28988a696030fcc2444aff858e330a4b6c29112d92bf62d78eac95f7102c67a45c38a92170c2d34af181f2381a41bc049106d0e3e1fa81bf0c1a12bc1c74aef87e63072575c3e11ee506f60de81e095c303a41f98f86959b054c6964ac388262aa255dc55d037e183424a83b494ab03c47af41ff9b7e086c0ff4a4f804a2aea4d9c9250a5224b24afc47712bd25ae071807a8a6b333c4d9416590e623cc0b2892c8a3f147c29a896b149e14ac52a4abb8046) (q (ReplayFast.packedGroup 6 0x97c65642d58eae1552162ccf319ee2b6a127c5b1049e1b842f342c3858624fc28e892a858726cc28e840a84bb0b7c12e82d884ef033c06a8b66832316ac2d88892801f18a43c9800e82e3060c0c48be2828f03946ca40d78306051a035c2d51361003e00786290c7a197c2cb819100d620140af84fd182d01ae314800f0cbe165c31e87bb0c52003c06b8191027236b41ec8171022a197c3c884bd13762a7403588ff168d064600786290322035c09c8dad07b209dc32f863d0b2e3bbc27e8cd71c0601ac703895e832318a432f8597001e18f43dd819084ef003c0af83fd0a01064600786290cbe165c31e88050c52197c00784bd137618bc314865f0b2e003c0af863d146e21aa06bc629001e035c08a815f182e0a5c32f85970b3a163431e8bb704ed035e00786290cbe165c31e87bb001e18a4767866306d2035c7778b9f0345035e314865f001e3b3c0af80d703220b0c35389ba858711fc06b41918346399441b40d78c52197c2c686510cc60da42cb800f02be18f44d783fd0c5e140466b84b10c1a21ac1658bbf067d003e314800f0cbe165c58f40c9831a06245cb406b8172020c4ac400f8c52197c2cb8793001e3bbc035863d185a257c40540b98cfa31da006c191001902966058bd080d718a400787931dde068c32f85970cc60da431e80891fc5003662c800c8057035c06c8c4e80430ab43d8400f801e0584314865f00421e4c05c8f850055003e3148793004201ac32f800f05be36b41fe82210af2157401581df170101ae035862901921e4c32f80210cc6165c0078b1f00e6031c6c88bc712be0b12035c62901920a5c3c9865f0042003c05c802b07ea0e5c18f8dad09ce29e403990790a022d2c0b085790aba0b6c331836902f60ad41a487931b5a2c0c1d585d71aaa020c380891d0a0a1ce4052806a819318a43c9865f0042003c05c802b07ea16742c68dad0c420322122c5ad0b5e2422081c44315d5032613981dd03be15e2052c0831da1003e3148793001e02e4010865f00560fd4310400f814a18a432f859d0b1a003c13a8dad089d029605c86290cbe16742c6800f04ea273433183490489003e31487930cbe008405c802b001e01cc3318793019203140138d050aba029419e40c98c7a0c2c1b480c9004e008c24f8d048057166c2c682c30871003e31480210056040c007895e8593036c2f542c380e641e2081c629004200ac00782c4805718f40ad813b0056040c0808c3c801f197c2cb86630c7a0c3416184a7001e3412162c1a30c52202a156c1891f8d003e667800f1f663f8a122c369157908160a5815117a905c653c80730535051e0c48be4817318a43c9847f004229e4039829b0c5e31ca04ccd4f1c350086314865f0b2e166c2ce858d1b5a1e4c1ec863d09fe13f405c8c8f02e2182c102830900420ab4154809902f23dac16484b91d8209d40a38b61058a09120a3c2a9028d0b2631487930cbe36b41b580b881330c24305859b0b3a163416484b908720e5483c883701310b262cd859d0b1a10f43fa843b074e026602f809910510086314865f017218f40b885970cc60084161c3130585008631484ff017218f432f81710c1608141648793061213f42cd859d0b1a36b41b58579097215640108da71d8209d2184c07106110dae2cd858d087a21fc3fa42c98cbe165c3c986630c7a0da47398e8910160a3c5c68d6d175d081631e86290cbe02e40b884fd0f2636b410282c90ab215e479683099cca307a161c63d0a69081631486630c7a197c05c81710616323c1a041718b2e12bc61a40b98c52197c2cb866302e202e462e84ad1b020daa05cc6290cbe1e4c2c680b90ca611fc5fd40b9840a18a4331819d06d205c432f85970c7a333c0b187930b1a0d246d68179004a366c60884ad0972143c306901d0abe1e1c14f829708fe02e45dc8c270ee609f462740b981722614511828f0b560c220b8c629040a0b0c32f85970c7a333c3318c5d095a1834189817085870814314866306d2197c2cb863d17ae3172102c6290f2613fc32f85970b1a198c1a48dad0c7a317c25684b90c1a0a7c20682b51b020aac2878e731b36194c3c386db1b3e0c7c161855f040a288c2d583c0881b103431e86290cbe165c62f84ad0c1a1634331850f1086194a206c6290cc60da431e865f0b2e317c256860d149e13fc73987930b1a143c32981a3081a3da4071847f18e723fc6064c5f8c5231763c98c1092cb36040ba430992ca26142f38d3d061131665fc8c2705c6317a62bc1bd0b4d30f60078d0490ff0ebc7964245848a224c442889920d221fa61ac60d095a26ea619c0eb1ccd30b66678e06977f16742c68273177e3db2615c16f055e00ba545cf61110a0cc447d425f8b92097c2d349a986ee30ba059c0b31845127e24f800e90c726a462a429d853a2a2a194c32910c530862e48274983f415c3fa49bb8b1a3a9a227c5d711d23a7a0a3cc8f1e5a113c4dd8c9705b23d841d5400d989e309c62f8bf9177203440a3800c98370bc478e4c1781ce33ac031806683232ee4603819117f12ebe3c88fcf175d26c64d4844f06fa30ba435c47f13611f3e43587cf10e52e76122886092bf257c5ce818517c930561478b74816701145b68b79188a30bc600820d0165304623f8bea981f08846d3495f82fe05f45cb48438616367a1e0c9850172) (ReplayFast.packedGroup 6 0x3b8a006c50509ee015426b80970122141404b800d00aa135c27b850d0c76183428581a50a0a0ff4773813509b23c9c26b804b0c5e18a42188423072a03b40cf8f0b010e08f401781b306ca30045e88c2f04aa304a076c4d90a0a3c9c14980ed01720a3c45140ed9126313c6008bab0023021400840978a0a13dc285862f0c52003402a809703360d942098097001a0154314819909b205ec0d64097801a01543178629012e067c1b280970c5e18a40068055033e129a059c0e51e8d025e0bc800d00aa13642828f2709ae012c0bd862f0c5213ec27b83fd034e071423f80ed141601ec2bb8221115a025c44980b31126071a0e2c7930b2215543064179801a07140d3805509b2141479384d70c5e18a427b83fd02f1071e50b8b5882f304d40bd817908561094286863b0c1a071c2af82050f2636b41eb42058c760c420bcc205082602e416f8178838b18bc314800d00aa067c09a84d90a0a3c9c26b804b09ee143431d864f0c1a093c20f8425089e3d241ca80bf038a00ba127c205082605ec1b28178838f18ec11081c71bfe2f320e3d01d1ed905e66278c0110fa2de2048c40d02f10156282824f0122003427b805503520c340bcc0890a1a18ec7f140558a0a093c048862f1ee200340bd862909f60ff40248b41033a038410382210436071c0bc8341056a0d945f78bd1185e12c40788054849f141427b850b0826093c317850501223dc45a1800d02f618a4264825f089e0b2405281b101060daa12fc41302f618bc3148441131e0ff427d847d141610ac27b80490a1a20dc22b863b0442071c396424f8a0a024400684f70a16104c31785051ee218a45a58b4302f613241278bef189e2de442180c8849f2d2c5a1817b09920d940ce80a5134e032629e81b0812313dc282850b0a0a13dc2d1800d0c5e18a428680c901210696110826d179903260d281a31e160ce477780bb8f260db2048c4130992024405d8bef16f217f460040bb8bae0e045bd85fd180502460bd84c90121029635f86c10d5634a4052849310862e5a052cb6f0eee2dc204bc291051e139a048cb431696024429e81b10d7e1b043558d29014a1ddc5f286d716e1003600684f7130902465bf8bf9189e21fc603400d8c5213ec0068091106e025c2828621001a0ff405d80910a0a3b9c209824e812318a40488833011e025e73780c9012d0246282800d1cca18a4220807109ee0ff477384130c5e143431d85eb012226a2127c62f09f620dc3148b690c5218bc1fe8579131e36b47a640d7830606245c1400d89f60ff4006824f09f613dc282825f0c52035c05d83fd001a15e431786291b620aca006c00d0c42141212fc50d0c76412a006c629001a0dc4664895f04bd0dc6044883284bf141400684f70b4618bc110862919921434264825f0cfa254c3c9836506720dc204bc80b0dc1003628284f70b4618bc110883f043615cc10380bb082618a41fe8471001a20cc28e8027012e10fc21c84630c9e0f544ac400d968600322d1c5a30a1911c628280bb00e211c427b850d0a3a193c21c44718812340a006cb7712be2d2c00689a908e211cc120424f906602244d940bb8a0a188405d857707fa13ec2e085050862157c1368ac5014620cc0e48b41013615bc314895f049d19f64af82b2849f0c7c43b886112a6173412740bb8a0a02ec310c4f70c42143205dc5770c5213ec4de8837019202ec33e49bd87fa02ec2bb862f0c5213ec4d980d7056526ce419808f172120ce4068fb6856721cc4368473181902ee2bb862f0c5213ec1fe80bb106e11f403d87b105662d9205dc6290aee18bc27b85050176143431d880501ae10242e084390aba13244d940bb89f60ff44068833199e03b405d8172936726f412f49a992be263a048c4570856143431d8090931f0b7c5a649858a1614124accd790a19224e0a581511791210e35f86c10d5634a47b3812a8bfb21fc07a85fd0d5a34a425584131e8e11fc0728441108521fe07a85fd0d5a34a41488f1a90fb14f407e487181ea17f2435cd41052505de326817690a30a3c37546e18a4a1b82421cad1175520d641a89130a5e24b241ac5190a462442292c525127e14c449645258a32149449a45a9819e16a2002c0d90009004606e80108eaf052c3ab47f782da30aa3fac0d50df51ede0a988508bfb05142fe47738b5a40d2167c14b1645087e10f82ce8ecf06643db46858ba639f20a4c1490d091b7606a86dc8eaf03543b3467586a619d237cc63f0df11c06604819518e11b86438887d0a2e21ca36dc98f0316061c5c346a7831206345ca467d90da21c428a8872893f10340ba443b852610ec231804f105d097e609849f0fee30ba045c08b04bd188631d85eb89f6412a282c62f0a09175e1c08bf28b4718ec40245918b32168c233455586163a7229ac29309b2068a28ecd051dae126c27243118c1a0c2c1b641c78c7e05bc188830f106a071c30645058c5231820d6c1ad1699139e769838114da2dea258cc4117de0b8461744af86ca129e4d48c40893f2fbc4f98bd083c715ac0f1444f81ca41e221dc2931ab610de2cf859708c5103631f8de6878318fc18788350c190dae1b583c11232145c48843c18a2a148449a43a7861a0db21b5c93f122614b449643099fa226bc2c8843685bf3b4c1c08e3b16f505e631d8ccf01121a6c19c817884bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6a456c62b1de5224e20186cc90ff004c2a4901f123921f63158ef30806004c1cb8ab1123921de4bf897690d70c6c54544f588ba004c01b867f09ea34a45aa8f83150920ce0a98b348b2f20cc569820f15a9117600983e507ce2d5221bc013072e2ac4543888a8273006c54040178c0e117400b8139010e137421b8fe088bb3c242cb859f0c0e152c2a684df1f2611744e98e2f01ae2582425c22110951dc630485490a9e27d43b88edb10970b5c6514843885a1bf2168c97d167902b62c789f5015a0b443294281844e29920dac28113ea06d241fc4030a1920ce5698af2901f007c030811c900f128c00d44338a1e14342e48432835b06b40bf817d17111f3e1f687cb885a3baa3d9c07100ea3c02006c00d001d1e3e24b81208efb06f467781e8807b41542c483f100791d5e4eb816f005d1b5e2b78cde82db05b436b8f368e5b194c052863089e303742784121875e1312068cbf51762316c0688c24815b02b4647812083e3039c0f846c98e5a1b220f8c0c11f85048e0e090008243048c090806f03e104c676c905502611cb624a81308e534154286471f805e206c83041c7834a071c149414980860522384c13305fd1c0627d84f900f50afe2b88bfc85730afc5e182b917a51be60918edb1fd119464fa86508def08cc40d46d789ee125426e816f0df11b2676c8ba109bd04c609181211c2204c233ed0551db2199679b8cdf0b11194611a85c71306164c2d34433897e10e2060c0e7018210ca327cc6b0442170462b464382c214022fec6230bb217f2146c28d00a9076611981d91bc502b60569045015d1886012802309aa04822ffc0b116e90e0e178828f06a607d41c187091aa117f60fa835305420bc437a45eb86a617646ee45d78b761e3a2e5c37900a9168e69e90048b2308c41a68c14871b0e344f6448d891a18e415186191949155638181768a6b0b0c2aa85e30a6a0a644794535a0b224ec29a88aa8ae715bc49b455592262494293892c8a6b192449e451d8efa402a26ac5c109a914161788dea89cf0bc42ff44d5875e3ec2253c615014d11c67968579101e0fec1494463969e199221dc3391c1d10ae2938a3a86cb0d945be40d181a22e9a210c17f1c75100e3038a9500250f5e009839716310f56304860714cd0e9e03b8e5286eb0dfc1ba8c3e872b1524667437386463c621b8c0c3004e100a1b2c18d0ead098e0758420815702ac13180251e210c4637b8c3b06ea3102170c2e1100d0c2603f864285fb132c1f184f285f734c470f42df8a76314216ec2a306423a02159cf2d084103b617e80ec84c314ec29e8c7884bf01dc71a4255846600ba127c1d705b9081619288f2838b039481d41ad97be06145cc41a98352061c0c28bb283532fdc0c58b94834b01240278292814b0294006893a814b02940d481a50cd207120d2c1a9014a13dc00681a5035a290475b8515146106960d480a5001a3bec75b8369053206bc2e5820514b626fc4ff8a57034a0d4c0fa86230f3e1e7467086f31bba35444c5833513bd081631b848f0a2a28fc4da89fb147a06941a981f50a86188c3cf8d0119c227646ee83351311071600687930366071428c8523146907164b3851512b506ce1b48662835302940d4800d20b219a418f8dad036607144df89ff14ae1e0417886eb051640ba0e2c31f038a0cec28a89b513f628f44c4828b0dd5071628a89b513f627646ac8a3c8367286428a8a10835b06ac4ae41a989ee003448f80a5001a06a4314879283530c7c4a68df30f2e32840d48515122906a650c89bf19c627fa0d2c31f1be505e60d4830d034505de1a6903281db0bec03d40bb91ea253a052c0a5001a24ec006885e81733bec49d40a5801a253a048c51713fe34344df4067872e212a006c0670a9200342a584f90f49019e27b80b900ce4164006806701220a5c13486290ca1024600684fb09f2019c5da864f01720244149826107a20f3405283b10abe1e92052c0670c9a13e427d800d01222ed405c82930c760a5c19c84d9182e28dc22084c9082618bc5a180bb02ea035c05240bb801a019c27d809109f22ed405c829706720db443540a5969202940bb81b0817313dc05c8067001a0dac3348f510ca102e6285800d00ce193405c8787052d02e600684f900ce193405d8dad03f6024432f843f19be13ec5da829706720c7c05c81ac817702ec033863b001a13ec27c864d176a03b43e58f4e81db06a40d3897509ae0f044e140bb80ce003427d84f9176a18ec05d800d09f613e40338bb50c7637242f580d71e9d02ee05d84d7062102ee1d381a280cf13dc076817901763d0c335800d00ce024472c850d20ee1c0443940ed82f202ec7a1866b001a019c048829309aa069413380ed0a1a0c2205dc06702f2024400682050cd6197405d81c5052613540d9420580ce05e43c98372838f0f3401740bb9ea232e2033c1790122003405d806710d502ee00680bb00cf038c0248066817705e404885350e520c3405d81c58cd6197431e843a82f313dc0bc41b38d922e141a041ad81061c7a0d2c3471b020d0a0bcc62902f214440488bea82f318a400680910a1a07ec4d7865f06d505de29e87b31c762ee2076c511177a31c40c587ce80cf13e427d8066812f16b467d8abe812330cc006403f81d600fc031829a80ab16b46188abe801b14140bb800d07fa) (q (ReplayFast.packedGroup 6 0xa322a5c81b06b115264b78e908a2316bc2de889689f30a3c4b644f5910e22ec7ce88d289d727041478a5a807b35ec113803c800b00143be449f800a193a060c005018107c600281f08907001451c424f800a093a235c0051451022e002808a88bb001424f440d800a103222cc00512c909660028258886f00147394435800a2eb2219c005173504fe002813e8807001457d43d7800a40721c7c005071d0f560028aba84af001412b43c1800a32da1dfc0050aa50e6e00287ba87270014402437f800a341a04ac00501290dee0028e8286b300146c04355800a3d22193c005199d0c260028458823f001408f42d7800a39aa16ac0051da90b460028eb8853b00146c44289800a3362140c005197109d60028d7084e7001466b4271800a33d2135c0051999092e00285a6848f0014306421f800a18fc6bd835920a9087668688da84370e1c1e34069864a01a210cc35b1d15026e04d8d728317062c5f842099d921d5a034c06910b9080e3648d7483f7001431f8d811a3907460c681891725072e432832f10f506e66788d0b0c3e23820dbc26b1a2506d65c582ad06f63f320c8c00506b100f601e8d7a82bb0334184408d8ba6023209cc4f92029045e01b8716821f010423540eb8c2e155a003c1531005000e00380028173185439840ad87c627e2046c34d19c90146078818519b5005e448832311e5004e07583f90445002643d832510d1001600286291b2618bc002c013072e18040468005001201440568801002e10da056c60900ea212a00bc009000a02340288771002d0146004800500260e5c2cf86010b1e01441ea8e45101e01d476e880108720b42028c08d00a223dc00280090b42200431888430b1e2884139806308d2193418f860706862f1c1e08e89162602e42e985cb06a9014604686310c9a0024002801780260e5c2cf858f10762f02004c005011a004c1cb85a10c12163c004801705b23b2c0288b5710020fec47b80710f0a2aaa028c08d002e182416c8ecb153e16842c7805108d223dc42182710806004c1cb85490a96231c46488bf1196220430a8759132206442e6824705a90146002808d002e100c1eb8f16802f0024002808d151218c400983970a92163c2a5889316ae20041fd8071040e0acc5558413043a014477f83bf16a62d7c4038aae80130234304800905b23b2c54f88c480130014046863111260c7c00983970c12163c2a588f508d220041fd807110b22aac7de8939127623144fa85cd0c2624f2002c08d001223dc0028b1c8013001430083d500260e5c21a40058b4218242c780050636002440088f71086086c110827502ba0234304880104420b5c4744009800a002400b8225168a02b43728f2913ea004c1cb859f0b1e10e428881171e1a205a056c0ad011a005c4bc83f121023b6c00280090c1218042a4854f1c2e0b5c37c811b0942014401189a50152104c10f810f04220824571410f951204e400940ad802e1b9404680050b42182418d8017015a15244fa8b17039224dc7d1893c815b0a2430485490a96153c70b8937127223cc49d82d70b56173446285e7064e3c1444889f51279005e002808d1e2d0016004808d0c622a2400985a10a92163c2a5831f144219340028469100223dc4218063040e0acc028827308260d1c00b810f0942045c00d8817157214ec5a84017927a224449c893b0b76384c2e68eae800b0234318864d0012167c00286e503f610ca002c08d0c6219340048a211512004c1cb859f0b1e01442cb80ad068e005c21c85110942045c0da8a83000a2a3a0dac7d50fae13d403e8814802f3c2404680091442165c0288a890faa11740098037048205ec00b40ad80120234510859700a211742d0858f04e63c24056410f811a1b3431840ad847a0234318864d0012288418f8a89002600dc2a4893d126e1f542d9860f1f461e6433f86c50d9602b415a848303a223cc0dc81b70b060d3c0d840ad811a2a243ea8ed9002600dc120817b19920a72004c08d1512004c1cb85a10c1215242c7854b080602b416c8ecb153e002440088f71086081c15982710826220446388bf0f7a29d41cd86dd132100260468f170dca0234144860905b23b2c54f8403151208f44fa81b508ba004c01b8051155a2b3c10f80f3021e1a9435086cf001208447974009801219fa0dac5490a9627844f189db13ca279c30a899e815b02344498630811b06d40e5808d015a18ac47b8b0706fe2cf20e5c62b16c618ac0da80ad14c23ba447b84eb050205742c78653162e1684304886a82bb004c01b8b35159220cc53e8ad915ee2b9c1f38247008a080a056c1b5015a0e4c2a5854f02ba086454680f9011a3ba472284a110762d244568b1700260e5c2cf858f087215242a7854d120624dc3eb889114ee2acc01781cb049601f4542815309e920ee76e8f090fad02b631580ad1de620ec2d086090636163c32981b51dd22c5c00983970b3e163c21c890312fa2aca41dc281036910de1ea8435886a0b465ab887e815b18ac056421f95be14fc56e40ad836a3bcc77485a10c1215242a580ad127a24dc49c860f12761734140831b107616842c7827105a106d60da862b16c506d62c7883f036a18ac32941b593ea100c43e81b50a9e193410f88f7086d23d60098397086a100c43f43d780260e5c2cf858f0a1a142c4fa83d71d82) (ReplayFast.packedGroup 6 0x30040bc8a1b17dd05e60928535034230041b98c551ee22f44058817b0a7a05e46278e3f16f20574220844d0a361484624892b1b5a0f620aecf7d02ba1a6411e86a3067a0ad40054399884a142a1b9cc5302a614ec2d486c30e860e641f483728733314c0a9853b0b521b0c3a186c11a521afc34a81a118023154067817b16122c146278e3f16f201fc04f809d109e3df42de822b0bba10041f3837389e60be6264853484db2e8c29b424180821f64054875d18923e2462241f38c5e314a0d0c1630162068c0d08aa70342033c62a84a101ee055c0bd84bb097e314c622813b0a760f9c2648acc83df058c05881a683432f440a580f30f5e06845f78bd101e6052c067800302f639047f684a1056a07bc70f86950ebe1afc4d881b10c0214ec6278c530786056c052850083df2f440a58e41094206845f780cf02f607bc0d88601089a14ec6278c4918a60fb40ad8aec83df2f440a581631fda02c40f78349034d07be0bd808517a203cc35f86b702d2101c2a9816704621b0469485dd08822c245828601089a313c6248c550f9e2de42558f1b0b7a162c74641a197a203cc0a5803302c6154c04280cf008202c40bd8b05024a06841a481f30d7e1b0436286950d561adc35080b710e2043c0b385dd0c4a0dcc15381ef04621ff437a41f397a203cc0a58085019e05ec0d881550d321aec05b851502d107be264844103de07cc3cc801507ba0ef41c283d3189105565e8814b02f61a8c3578e411fda21c408784a109d20ad417884c918a630bc0a6c16114e614020a4c23d04da3c6c5bc411785c6043e0a28e20804718bc61740119ee23152001c61300462f44306800318a605540088c0102f6066c0ce8bef1756133c29d80cf015f34ac52a402b8d7e06c2011c00318a60044600820700ea05ec309819b033a2fbc62a8bab099e14ec72284bf019e128462283e70291000e30682ef0c1e18240088c01033a2eac067800317de183462a8f7117a205ec29a8a79094214f46278e3f16f201fc17c8e5705e2146c4f940038022300400180ff1c91004601580230022022e2168c548023022c5d5860d02a20044627408b8c1a00ac011800305de01c45858f0b0b9202bc777845b011626c2057c42318a902a62168431189e13c4622402b8046104c30682ef02f62de4040802b02a212ac07e868f0d161abc35b84af033e2fbc07a8f070a2605a2015cbab15362de4011841300061834103807102f6054421080fd0dba11042378bdb189d008e001860d040e01c403c817b161600ac54d8bab02a2033c01184811dca11045bc8f7d00620bec34c86970a761a0c62a8c530736045a011c0cf02a2081c03a807100f2313c0a6810f015202bc01184411c3e1a643418033006e31545e88a0f1889043e0878b78815f313c0a88085015e02a401383d3099209045f784d918a626047ad8d3309e5090606780f51e0e1ac41be8e5d187609b4609414d87ca0fa46228c531f1212e462a402b80060fac627860d040e05ec29e8f7702a20fac5bc802b0062313c07e87d5048211d449d41179c3a2f4462280f30731006e023820700e201e43cc83e10bd9000e00d8c490c1a0bbc103807100f205ec0018b79029a2eac2448c4f07c2093408b8bee891301e4038801b091105360a8814d0bdb1224627414d87c2043a001cc550c1a054400d8c49040e01e40bd8ee71eee143c6278bab029a0f843738002829b006c62480470c1a081c0388079015e3b9c7bb850b0f0e313c2f684a10f660f840a68bd08c271834307c2ef095d11e6023803707be090208bc19f095d006e62a811716f2104c62480470c1a0bbc103807502a2035423c8c4f084a31141ef801b0dba12846008e45209229e4304c0a5136111e606a80311892011c1f086090a7a11e2304c4431891045e2098c490c1a10b42188c4f188a054406e8609008e0f9401b82070ce21c8400d807500f2124423c811720d518361138c2e8c13110477786e689af3c9c62a43c397a20f741fc83f307da314c62290491892053c1c3844d09960f0c33b8722823f135c08f42fb819e0bec2d4403d807a2a9a303c5e5036118060a58010820b1afc36086ab0d421ddc08280568bcf03740678c4f106e2eaa188c0a5062117962f2818917dd17962f2863115322c2c14e45e582b605ec0c1879b180117660a2814b17de377c5e845d799922eaa2b2cee718a9123619685f311990dce04280f10d7e1b0434a86ab0d6e1a84551877702ce002c02b8625091907c61b98856821f01fc02080d50062043c12041b78bb207d42b240c183e203040db45cb8c66175a2d3c4950781168633485a111e6140c32f8dad1276163446e8939051e194c18f86ea81330d3404c81768b4319a40d988728b3f0cb47cd8d630cb515561928231108e17c42fa87ef0aa9165e30f88dc8b1f18e481f45838dfe19cc42481768aaf19a46ff45539152140c45a85171155140e45385031e86228c45588b10cc6227c45088a50cd222cc6f8877b0ee5140e45488ab0aa6145445183491142227c1538639114a22c433488b31be20c942d6877b1f96368c2c1879d0a0616146ed88af07a21624314850d0bca11a413045539d2622aa2a7c4b5048d0d2e30584b505b1095611b82548433086447e834b11cd15364fe8a15069618dc51289fd136e285452284050b5e0a3c81e428d8ba6))) (q (ReplayFast.packedGroup 6 0x43e49c82ed11b904160e18d090556366a077c0af0a6a12542a98669127e237430f83671a1a1ea4379905506b2049417588c4818b0314334893e818b031419b88c511ba0ce44488f9d1275031647980c5112208bc057817b063e24ec2d0893f0b9e339c46e40c591e602bc326831f1e7a19a429a88c5054624b449f83510262130c48e848f0c32165c2c340af90e619a429240a989ee003a050cdc707ee18a46d7408b843e147a02bc53510e501462ae82cd09060dec1da402381ee047c09d401b8536001e0038c4f0bca000c008c53d10e5001e02b8051000e314c00d8c0118aa3dc45e883f900462de406a80030bb217940458c3b1362058408281b101421324269851b189238ec00840a181e204ac4f986ad065a0282045c00718a6006c6008c5507f2000c04580a50a0212b422e408b8006006c600800718a605846e484ae80a3001c629841300a202cc5d5405180a2015e0778bee80a3008c5bc807f0826001c629801b180231547b88bd101aa000c2ec85e501e2014402b84c9025627cc3568d29013a0cb40528c3a80af0fe4280864304be11044d884af061a0572028c02316f201fc0038c530036300462a8f7117a203542f284a100a2015c58d869f0d2a146c05b4023803630040018b0b064e381a00dc01b000e07ca00dc00718a6000c00d8bef136202946e8401b800e314c1fe80af185e010c0118c55000e314c00185d90bca2c2c1cd8bd1006621cc6648ee71756313c00d810f1c1a1e3435882f708de1e6200dc0330046315400d84a10006176417882f51fda09043524023803612840038c5300062de4011815f1bbe2fbc062808b0a01008e0548b7902c6001c62980030bb217945e880f301de2fbc096812f07ba0fe46278895049a1a3c3578023025104be0038c53003612840458642825b30bc2f28bd116f202bc0778bef003602a407e8f810826058c44a8c4f018a12840038c530116216c28040fd8d1e03f4357810e81df001c629800316160a22062c00707fa314a054cb7918aa006c250800718a617940018b0b07ea03145f7815b0a0202944d880a90a1a32a41c740c581ea001c62983f5072e3154057801b0942000c2ec85e5011629e43218853185e2f441bb80c501de04a408b8c2301fa3e042098a91076215bc10040fd8d1e1a8c17881f681df03d404086ad0d561ae435f81690a2606c2062c0f5010204ac71889f30d5a123c30c8d290d72129478d81671f2e1cda045c0f5000e314c00185d90bca1324052812b011630ea057c00718a6037406a8c4f16f20fe42b2401b8006006c06a80cf015d006e62a800718a6006c2f28003097621ba045c08b0d59006e0038c53000617642f28bd1006603cc7208cdb0d3e1a9435b8c550f5e14f45d58c4f009203941fc878908aa31247738b7901022aa40b484130a26006c58d807b02b62fba057c5d716f1008e17a8022815309bc5ce408b9a521ae406a81f0807b31d470f401186e22eaa003c53b0bca21cc001c1791756022c62783a50022314c01e8bef099e14ec0018b7901aa05ec62483e3000d022e0088c5307d214fc0018b7901aa00f45f7817b099e001a001c01118a6000c627853f0151000e0bc8bab00060044629803d17de1344624808b07d502a617c800382f22eac7bb80030d6a1cd4358801118a600f45f7814500863154054853b00b613ca001c179175603840088c53007a2fbc001817b015e0314132877710e2310425882e501de2f446008c231a72324c3c2902d1e1503160088c53007a2fbc0a2817b099e04ba057c01118a600f45f78179175606743db8c00810f14ec0d84011802239a400881791756000c41b815f02c230bc2578bd1007a2fbc0bc8bab033a300462a808707d6104c2168b7909560554347408782f22eac072803d17de000c0bd8b0b1892134c3bb89f30d5a0ad415d82bd1a5230ec609814903d207840de80250ab60d540624011807a2fbc0bc8bab000605ec0088c4f106e057c0b08bd1010e0e943bb84d31891021e617817917561aac35f80af01aa021a057c03d17de05e45d58377025a31040ce8c00802300f45f7814502f603740088bd1015e00f45f7801117a203740bc8bab01fa06746208377185e05840a2817b09a6312430383ef020903f601e8bef00222f4407880dd02f630047688cdb1c661db437d84a1189213241f7864305e230ba008c0fd0022300207ec15f007a2fbc0a2817b03422de43fa80fd0992105c4298c44834300f45f781791756000c0708b4101f60fd46248c4509a6073420a8870807b06845e884d703422f440bc8bab033230040bd8c5302a614ec13c82fd189e0fa401e8b7901fa001c62a8413082e132c6228c49097e3e2201ecc5302f22eac29d81a117a2038401e853485fb09e40bc8bab0a7606845e881570092000c0bd80e500f60f741f68c490996001a13cc1791756037406a8c4f010f2de4043816b18a906860bc8bab0216068406e80d5189e2de40438e9705fa314c824853b04f2247217ec00302b6179a0d0c1a102f22eac0a5819f000605ec0d884af0a7614f40ac8c53106e313a0d0c14b021605e45d58199180205ec36086c30d421d0c72084a10342314c824853b18aa0bf46248f89082610c407e8b78834305e45d5819f0006056c41b8c4f0a7a0c4429a417982f20dcc31789b082f30dcc05283730342) (q (ReplayFast.packedGroup 6 0x18400f825d023a13843e885290f99012e024801b0fca018403182ff0c561e1a024c7c300921fac30f87b500420d243f082910b620b12024c01b0fca19a409d87e0803b007402487c7063e008400d87e500c2017c03180650f86012c3da833b0f7e0bc41b68e770fba1e042a9404b8f86007402487c71aaa1c0c68c8ce10f5a012c73b87dd0bd6154a025c7c30fd63eb43f040498042006c3f2806100be018c032836906720cdc3f587c30f6a1efc7ce87e0803b008400f801d195e1ec40a4805f00ca018403187bf0092012c3e182ff05e206b20a4c7b10042006c3f2833706de006c3f2804b009219a44af4021804225d43d840218092012c0a48180803700843f086410aa619ac00d414982f635aa010c7e11cee1f742a9828f00421f1c19288510f85008602f806305360124025814906d200820a4c04900961b6c4b487b082771ee400dc05f00c60a3c00d41338b7617bc2a9412f8ba240a2094c6690c61048e0c68189171d02c614588968143251c2a988970a2219d204cd059003100a632080198032253475b801911f20064192802901323e6467187030ed625042b787a3128d026600c88e2805322c400cc5e3027600642a9828f0051013e147855280530c942d686390ba608c41a680290c8a17c42fa809902ee02c438187490ea640141ff8cfc805308c42e986390f3e1e5c670874919422dd480285fb016211a47ec40198032118c1a4855311ca05a42b789488033178c027801902763adc31e8535116623944a18231051e306c2a085ab0fce22744a485710d0a1c0c6aa8ce311320c7c49981b71212102427785c902c203b46659065029100660508f430692178c09d863d009e048c20484ef024a04a41dd83cd005204bc2e48179049608dc12a881f0342003427b8d051a6e0064190899d13de273c0aa89ea80331724125822906061c0c3b58019140e0a3c4e485cd1fed006600c825708d61434806412f8bc6197c09184ef024a02840d28f43069204ec75b8297133204bc19183430c520672097c973132a05a44bd402982520f342f180a1024613bc09281a50812013c75b863d004a00a40998161133204bc72484db03420cfc43b819c834320a4123419d8a7630da097c63d0bc6048c2048161133204ba0b0c5c90466092a097c0a10bc618f4091840902661ca42f184ef024a04ba099c29704ae09642359038825f197c0d2862905bd04a62f1865f02463d0c7f9819f0c52138a092cba51a120f442b881fd009a04cc6b74123809e178c32f80a11e860d24264813b1d6e11040bd8125071a1424094812f174a342431484e3033e066c0998f7f05260afc13186fd0196048c4cc8bff1886311c5d483df070e00f2097c509071a28ac535812f034a06740d08161139226ac4e385cd1f81068623484770342289a0b0c2310ba60f3c2f483ff0ef2119c37185fe8253178c092850901420e347a1834902763adc1e883cb025e06740b08c1d034a04a40d0823114b21fcc50041a594062714531815514bd06865358a2b025208c40db89f70fe628b2094c12913561f044e3419d89d60a3c4e281291356271c20284a682c33adc2f1812507a204bc050838d0a1204ec0bd863d02c2330416b416189923ebc5e7800d09b230e45f6832113e504be2a68a42824b028405484950b120ecc28784c081433d0c1a485e3027618f40d081bd054e15bc027819d01420b442c4905507760f34092829d04aa170c417812f0b9a188c0b0899d05d633a42b1404f8092013c0d28ff31fe1028631e85e30cbe06842b781bd0276067405081cd025f298c4e4812f13dd0736459828f10a20df41ae41bd837a15bc50241bd8276268c2f18a01034218f42a1882b140606744fb85af036d067620484ef033a170a0d0c1a1027506de23b8405079d06864cc856f116625247b086eb11c906762bb823704661c0440f41798b92092c11b86f6829308dc0a4825482d3188c14787a3036e1da42c0851c82773adc09d88fa82ab1e8c39987f082773adc09d815482c3188c0fa856682ab22e42a9850511a104ee31e813b02aa05761d582d082ab16b475b8154829309cc5e2413b82763adc0a4415591da39e43cf87491f1a154a0a4c8ef0a2623c209dceb711e504be147812d183627da096c5af08ee168c3bf4129935611dc4e54127891e10146d0410f9bbe10cc26f410587da380a077c7ab0e9240142a940af815e015c492853501de23cc1a78017118a237409386f10dfe0594182401781de005c3c38891015e23cc29a88dd1aaa34643d68d9f127e3eb449d40ef802e37fc4488e890516031614b8006815f02bc37080170f2602bc49689130a5e21ca057c8ab1276005c1478003052e171c6ff87870e5a23cc462808d85de3d9200bc93b015e14d4334893f0aa6176c31d892d018a240c2e280ef048e127424d810511e608c4046893911ba23cc3eb8ce70a5a005c4898255199502361ad8d0b0f563384776808c820b0d6c14785350fae206446e852d1226332c2048939049607d414340ef81de182c14f85350aa624fc2b7810e81df182c496893b0a6a154c49f8937102224e4077810506d503be29a82af174a14b448940c581de24ec05785350aa60a3c48e80c50826142c55a842f126e1c1414b8fe681df03bc08fc66906d503be31d80af0a6a19a449f80ef05a20a7c2a98495020a) (ReplayFast.packedGroup 6 0x4b4475412581de140c48c40ef81d616bc0778016821b0dac0758413021a0494054890d0c2216e428140a9815216245988d9c824b1904287410d9226243c289891081d7104c47f40c59cc21e5c3398c830219005e08686ff1f5a0314468855304521dfc47288b7002e145c07540c58aa63eb406280551106173c1ad828f0372049446a856f0bc20f441bf88df0b12234c7e088d6824b3eb429688da821b1dec0868553051e15ea086c10d001214c4075410d9f5a03ac29488d9021a291c2a9410d9f5a11a430d88e1021a235423988dc821b0f447d3812481d73eb446d40d9850e029a062c8d90a52236a053c0af127901562d8829115b601543bc8c830aa60d6c52386e903d61b8c2e7822b050a18d42fb8cf908963eb405381b880ab1de46418553148e187402a40a79a12235204ec68103a9005600a8944811b249c046809d11de24a419280d9014e2362046c09d125619a44938553051e031433c88c1001e155c094808d11dd03662d6885c814f24ac6508ce30a05028618b8200813b102c49240559f5a236201cc287124e16bc23985d10a06020c14790050cd21dec49486730452015473088ef063e23041268298802b24d44a78921119e005433580390aa21d342868c6f06823a2458a895080730cbc4a84015813a00e400a863b129e23f4744893f11ce08d40aa894b0f8a2a5a04ec8cf11360cb44a7889b119e00e447e8d7d1d1100e6467894f003f0a8c473832105e220e42a940159216005400f86170a8218dc2028921091e10741ce87ff0f2a26e43ad87630e961cf47e284a90102043401c852b09961334343868905460a943f490428073248400f80150c6e123c3ff89b90c2e101405380d908ee0fa43ca875b0e963f143b1873d095200e41ce810d010211b420e854109e61d1c39f87410e6a1c843888d290a6e02740ca8193014203ac34482a1054a053c1e48687105a024a0a7c7950eb616ac0a740eb8f2a13cc3a3875b0b5617e43b080eb0c4e053e2e68af9047e3f02075c2f30fd20e22050c7210dde16ac12180eb056e0aec57c862707920b9c3438045012607b402e4015924228bc247801f0c2e150431b8405073a16d43ff87951372029c3ad876307d214e43a5873d1f8a12a401c8081021a215400a87450d7a13cc29584cd2106059a00ac0d900621c9c348847b013a111c221876f0d0e08b400a4039891e0e74254814f0949007e4ee80a113aa15443a6801f007227c2050c9d513ba27a42a8874d073a101429c89a0813712641588246800709540bc8002807327a423b89d48007000c5ae81a51d463a240508369129e24d448585d30c6e0a3c2d78405007208d40578f1308ee1dec161836b0e5613dc0bb809b083500e674488e7113619d44a583591136239c46782a105e2167c01c40a180063a2421d8dd906321654329866912aa226c14d836a80070ce40018931129e18dc1b48099122a101c4718669191e1984050890680070cdc19c800306d22554467889b11ce3a2415082f10b3e08ac4a285fd1419000e0d983371d120ce402782970536000c10e8487015204a210ec22b04390a6e1158099043b233c47382a105e217f42cf8a4a807315bc4a24003800619340578039001a313201cc8e7007224620d9c339113619a40d9417984aa05e410e833905363a2418f804f053a16c41ad829f116e187c162429f9f3a236c28b80ae853b173c4408f3f1105087614d8339112e232c471821d116105e60bc885f015d087630f84e682f3154c12a829b04aa3a8c0578963043a1ea437987ab0e922d7431d906f117613d42be828f0b8e08d4482831b056205e447f857a843b145c10e429b866e06941ac4255923e09542ab829a84ab0a6c33482548537248448d851712390a3645c88ef02ba23b2145c099050f06ac0044279852203120bcc279043e05e213cc5e120c909ce11b84110495097e65e8a5d0a26294212cc6691bf5095627c80c4849b167432e8cc4849319a432a4229864a160a111c5490189072e7dc8172834307243f640098dc208a440581a110f60cc40e5800910c21a4c6dc88750cba154c2d98879051e21cc124879f0e9240140978a13044621b2124c1a10452072c43d833110c200243498dbb10e908a6114887884830a9c181422990e608a443081a110f6154c29e828c84670a442e8847300a9025604a84348453068443d822904661a4c43a8d650f3e1d242a98f8d10f108ce0d0887b10ca0ca443c42318a0a154a114c55310d2068443d864910f1088e43d800906620dfc43041a190f24144439401b8036068210fc01b04a9082600d854a8403006c10440138036004a0fec01b0f1d07d600d871e81db006c07641f380361fda0f8c01b080507a600d880883c3006c53441cd803620c20dec01b105106de00d8222835b006c41241a58036208a0c6c01b143905e600d882082ef006c40f4161803620720a4c01b103504ee00d8818824f006c3a8411d8036103a03dc01b092d019600d8cd2805f006c0174063803601ea030c53d1895017e31e82d10a19012e1df82d880930ce418d4021984a0b8c62d401f8b6a049a00ec7791e25006e00d87e5003a01246fd87e100921f0c010801b0fca018402f806300ca19a43f58fad0f521bcc00f87bf009609242b787dd0afa1ee2025c05f00c60db414d8cd4803f0074025801b0fca)))) (q (q (ReplayFast.packedGroup 6 0x2c552803b01ca03a45498a7b030a1fe47be827d0882078c572400b8d56000455b80430a8e1514078800b012605ec0c2807d01862a4a01dc001156e151c2a1815f03c2282c586867b15c9002e0008ab71e46002c17880448057004c1ef8b2b07ca2cbc1ee87150d2a000459c8e631dce0e942208a7b15262e2c7be40138e2a1aac38e86d10e0e00dc0008ab700762ccc020804d154a057c01580cb01b60374054803d15ea2cbc5728ac70026045c586402b806e1c1c01d8b3300022adc021805900ba00ac0238af48057000455b804300b21c1c01b805d040e00ec599804d154a057c0f48b2f00562a4c1fe896a805700ec599804d154a057c38c868f0e2a1c8401b8051165600ac0738a7b0fa62b1c029cf71167101462a28543010d013601b870700762ccc38a86ab0e42000455b804300b2151c2a2854301e2024c028805d009a011c5498af500fe29ec0738053161a004c0db8b2f07de2cac043c4450789014e108820d15ae06ec57240518e0e1aa438e86d100022adc02980db01aa037457a8a7b165e004c0058b0d056a2ce4077842d01562b5a026c001156e01043bb84c91e461aa4021805900ba011c57a804d16422a8456381f71c820ad417984a1029a2c32026c0e300022adc79180f105c20b94586881315c9011e10980458c5e2c32020c001156e010c02c817d030a061c5638a9316422a8457a80db00ba082c1078ae51b7e2b5a01dc7070d52000455b803b154a03c42518f8a807b151c2a0805301b6035457a8a7b0d361f7c11e81d315ad00ee38a803b158e1c4c360803d14f6022459c816b008203745974041811203e402c816b165e14fc0d8817b1c0d00f638986c100022adc02c80d50312021a01dc6ab00021edc55b402b8e0e000455b804300b20fbc07d820700ba034c06f8a93176a2bd2000c0010a760142000c02b007a2b1c0cd8b2100022a947678041099200ec595400180560004592803516660f9c02c84a301921c4c3a082f909d900f60008b25006a2ccc1f3803d154a128c06489ad1c8100f60008b25006a2ccc1f3802b00b2150c76784c9007a2a4c0cf8b21008a010602080db01ba2bd40aa8b2e80833b3c2648001164a00d459983e7005629c40a282d5058e0ddc586403d9d9e13240008b25006a2ccc1f3802b02f600dc02c8a710a8e15142a08041019e051415a803d1656136c16a8483058e2b5c5868211013901162798b2b0e7e1c8410d403b80022c941ef854304361c3c3aa802b02f606640cd8a9316421134136402b807600ac599403b8076377c5528001164a01641f384a301921c4c38387410d5213b472084c919a22b1a01dc02b0a762cca015ca7105110006000815315ea29c41c08191161900060a98af50002066c05a4001958e0004597802b166614e41f4817b02a62bd406f80590076067c54986010892021455280b71d9e1a64264874309e500ee05a8af4805700ec5638045005500ee0bd8001165e054c57a854501fe388c50d81991c922c842648a93165609fc083869d007501160a98af5008a02140bc404581e600cc1fa815b02f6054c57a8001165e037c02c85470a8a0564549853d015e336c35f84a10126011c0228b2b15ca33b438580bd009905660008601165d00060008051966600d63148b3a80572c3c552400187e6054c57a8193000200ac0ac817e8057018c3cd80e5158e0594549400182a62bd4538802b00022b940c68b2b006a06cc109820f161a2b5c0ac83d5086d00d65388033006a06545528ad7005a01441cf41b3808e036c02c85450a8619c439084cb078d065601a803115ae2cb453d418d871615a421381948003082c000402b82f6054c57a80db00b229c402d83e316560e2c2b484270a760654572818d0da600aa0cacf750ad607041c8824a831b151c2a1818c8327054c57a822702fd06360fc827b04fa2c840cf8a9282ff0e04586400182f6036c02c800102f32a4c0cf80b586f22c82000c0450a8e150c13e81f90da61b543388699000202d20a9c15316721094577415582ae00fa0a9c15502a5059e25f8b3882cb05fc0044155965e29c40ad83f5044a2ed40c68a9301ce29ec21b8545099213645958b5b0d3a041a0a9cb33029f2cbc29f8096828b05ec5b984a1159903be2a38541057a0752064c5450a82128c1d140af81ba0322054c0dd01b62cbc57a821703d101660a28ab702962a9407b8151161a054c5998059028229c42a285430a823b3c0118e490992128425e8b2b1e8a2c9201ec44d0079029e3cd86a6812f029c057893b0b5a025c47980a90aa603bc00c89130aaa24b2077c097029e00240778553012e23cc1838d190f42029c55f893a829f081405340578aa6029c04b88f311ba015c1a7893b02d23e642b9893881df025c0b240a991ba24ec49f85cf012e23cc053861f0f15025e05380af015224ec4c6855312e2174c04b40a991ba24ec05380a90692154c82985d3051e2314349907f126d03ae04782ac8153029c6dc88c511ba08c449d40958c7a36e404a8fc880730dac07780a9106a00e402b40a981d6104c0a7850f015100e628d803881d7053c07780eb014e145449940eb81de03ac0aa891d0a2a246a0aac5d10b5e3abc6cc414f86d6049632086690106029a086c6690492003463f40ef821a245c07789190cd204941478007052e19e42ab8913117a) (q (ReplayFast.packedGroup 6 0x4041e04011837a006c168824f029100160198013000a31a401a8bd900462fd4008817b01e2037429e8cda80230014634802317ea062400840218356025a009c4a1006d00160028c0507f231bc7738b7d00462fd401a8bd901e2050c0be802109420444554869f08261a54009402187f200140158c0500462fd40be8c6f1dce2df4040803517b200ec264864300e6316c07e809f08263d1a002c0050992008401e8041007e2df2020c41300462fd401a8bd901e2050c09586b10e4a1ab469480d50926027c5d8807d18de10946328e4b088211543fd8c66807b0014264802317ea00d45ec80211636128401e8be8807f38fc637401387f23b9423f80b316fa1104009403d800a13240118bf5006a2f6407881430caa326471f847f01662df42208021176221140954021804606245fa4005806a00145ec802317ea195464c8e3f08fe02cc7a38b7d08822ec413b807300fe128472b400598de015c71f8b7d00462fd401a8bd901e2050c01f803d0312319c289851b000a1284088869f0d2a3df45d88455122100161fc803517b2008c5fa8b3f0d6629e43218c5b00423e441c08e0d08ca114c00382b51ac2095c0028262807b008c5fa818907f200d401e8bd8807f008c5fa818907f200d45ec84d3007b2c6c2508643186626c201dc8710d5a34a41af84aa806f31bc4c3850c806b2cfc04b853b18de0e6c636402180462fd43178cbb0041008e01a802300ad00d629d8c6d0046056c59f84368047008c019cc6d0a76025a011c4f7004600cc29e8c6902b618bc01f89b0805703540158b7c806700cc59f803518d200dc0bd803d180a0bec5d8804101b6035401d8c3b16fa114422b846b052d010601a8c6902b600cc01e84d918ce00dc0bd8c0505f62ec441b820708f231bc6328425160100f601b803518d200cc0cc8bb118de3dc471f836517b100de43981831cde301201acb3f0512132426c8c6702f60f8401980af0d8e1afc209872109223cc463283851fbd008e0ad8b3f02a2052c62d802317b100ce01980350a6a00d4019853d0a7631a463683f902b61404250803c806b00cc01a8523001100d6439818319a23012019c441006600d4636853b10e640640c7818318c630143c88295136100d622080428067110401a853d0a7631a46368033089e2ec201ac041006e110448e8035008713640198c671762110c2278c68806b110480b8c6f006a1b5c76b403598ce1374221849b006a31a2020c4a1012e00f601b8bd9088214f429d8c6918de31b41fc87cb00662df45d88199038a2b0c602403b81aa033c5be8eef176100de04b80f70a7631bc3ba8c6c806b0fcc0894033888211346768c66806308f413c402b967e037406d80cf18d230ec5d88f771e16172412d83551ddd004e7be8bb08017004c1d7802b0c0613141fe86050b3218fc00585070b823b14204862f1e6e13fc0198063201e03842308f9307520d0c16c402b8026002c28385c10ab21024018807700de00ac0ed80ed09fe04840fe834b006a178c125823b068500d6015803100ee01bc076800b09fe18c4283866a8057004c1d7855900563cdc1614031802617041d78ec50066403c785803107523cdc7c9829280630ebc2e08ec5006615640ed80310aea0ebc2e08ec50066403c0098063014618bc0fe403387f611f403140318aea0ebc2e0900f1e1615640ed80130016141c76280631dee028c0fe807b1e6e18a4655843707ae0d645458031000d004e00584bb0a0e17041d78ec50ab2104c00983fb08fa10b40328063028204640ab84d5042a00cc31f89d1068a117c4748b3716222ba45948acb14fe08341f386dc806715641fd85c1075e3b1423e80630232303c2a7402b881218f42f1849e8027002c25a85c1075e3b142ac900f0026210416683c1075e002c2ac85c11d8a403c00988410a0e00ac073866b05a601aa018cffb01a100ae2ba8ac4802701bc08c86211959002e2e083af1d8a102421e8d1501d232b41fd8ac5004a13fc7d88119098d00060158001156e004c55280f1006a2ccc01982650d5a002c592803707e6150c0188441015a2cac01d8e8714f500c62a2854700022adc0098aa501e200c4021866f00162c9401b83f315c229ec03f8b3915261094721403b80022adc0098aa501e200c401b80430882115454980cd00fe065c01d4013806e002c592801307322ce2019c001099e2ada018c00b164a00cc552816700162c9401b803114f610a42a187db07e615bc1dc403780162c94538814f166600dc0198aa5097a0e4a01bcb2f01ba053c599800b164a000455b80590a8a00ac29e803d154a03c466d81b109421afc36087210d561b2c0818f071656132401b403d808200f201bc38b1b4a3e2422084130d8e016c72a862f006d01060a78053166500f65978001156e2b1c07a817d00822a4c042803c80832b1c022807d010229ec070800b00822c92022c001156e05f407a8b2f008601642a385450cde1b0405740419f1e2ce201ec0d300162c940008ab7008601642a385450cde00ec3568441088a04ac59584c91b4900ee2a385450ba9004e00581671649002e0058035166615042a283e7002500de58680ef15ad00ae0008189156d004e1d184a10742104c2858b38801700dc0008ab70e3a1c5438386d90d2a1aa400983dd00b60f9c1f283df16662cbc595802b15ea) (ReplayFast.packedGroup 6 0xc601a80970b4a145c2b789450062287c5048d551d2a1c0a018c40508ee129a003c0970a2e001c03b894e800f128400380310029001e01e85bf00360a443348653000e00346408d6d025100f62df8097006a16f4202848f0032239c039803d0dda1cec30c82c1039214ec693855e806b025c01a84a1120e142c03a40438a76018201ec6df0e5e006c23b8afd083216142e683970ade265c803832d034100d600d8034805b006c028400b812e002c28b802c806b01a4483400b805a006c005402d812e00f449a8669010624c2013c36900cd007e04c80668037006c161801b0aae023404b81250a2624c200dc02d06d6009c0338131005a00d400c801f0c16010c26e84e5014a04d46fd8f6d04320db4316801a8087009c0168067006a007c021863b17962132021c3cd00ce00b401a801f004e171c31d8135043e2f2c1b68309034d00d62ab801f208e0abc1588339046a009c03385c706d604c408e826b00920c64021850b006a116c229868d038d00d630584e5033e0a4c34684250069012615782b102de07cc0b681f5006a0f342858767084a0a4a01bc63b021d007e00f802d804e171c334825920b21cb4052822700ce36b438481391aed008e31d8246803f18ec168802700ce0064011801f123618644988027003218ec123848b126a18d400b88db0f521e9c1ab82f10c3e0a8437982dd15820ba4478892f03d600b438d8036803f009c00c863b00ae0054123894f003e23f419c802d0f92076401bc16f0291008e28580270032025c2e3863b0cae0ce4123848b0046015c4a788fd121604b42a940238a16171c32b8339063e24d4478891b05460d4430c80230b0d00b611a8048804f009c03340259f9205bc1044011805a009400840278f0e0cec79e85c70c7601ec315862903fe34247d08177004e02fc1398237006e077c79087831fa500de01b807900fb1e942bc81dd1ca101ee08f878680ab249c02a892a803b173457c801c806319a401840778cd208f402840758cd208f408682911a2e001a02ac055111901ce196801880e3002c49a406b807201a64858055110d019e010800880cb063c7ea406396d606140c5405f9bea07c202ec0d70346002202cc50f00021432025c62d0095010e250800280830104017804309f60b0a021c05d005e08d402180590c9609bc31f805f037e20f418d824703ae05bc0a482c280bf19ac431405d805e1b82020c041005e010c3358981012d016611a8c210086143a020c02f046a30842c989830c9609bc11083fb0af211fc73a83d1058500be11a826f0c96260c0218c210cce016418d83690c7e00bc0c8805c805f192c4c18043046a30841378dbf0cce0da402c831b005e18fc123856d008201762878327001205cc04786a6805f260c11a826f0c96010c610866700b20c6c1b4805d1b96075c6ef850f0c7e0c9c4cd804b005e023c159805e80bb260c11a826f0c96010c610866700b2017202fc261036a21ca02ec2350636143c33383691f3e0794004807100ea3654053405986d20c4c15882a91c9e01d409b80090a1e05c2027c95111f612144724047808e28d42898a32808f146c28a8a4880530b4416584c28047187c46d400b9262015444740018a0e0004499888f0b76008c49a80970eca1e7c3a48931111e0a4409781ab1222026400440018016008c000830100520eac31f82d1008b24ac01ec513012d002e014800106020eac1ac803d035a0a5c027800b063e0c540d2834b06d236340b980eb0011002e000800b060200a41d583590aa6025c022822b0b76013c25a8e130a2a1e7c36f825103920b6c1778e130f421c340d58dcf008e2352022c51505162222014c00b003200a44418231112d00a60058019005219b43d0870d05e240442a940298052002c00c866d0f3e1d242dd809711c60a4409788d50356011a014c507068e002c2f9866b0009002e000800b0a0e008c4a88d69068e22640228019012e3adc1b480a1122e3b241d4894d03ce250c14884730ac2073c4ab8c188017141c011895100020c041d5805f1252002c75b8527122d002e2838d688003141c005802312a2000448b80991ad100062838a8b0a0e002c44c80010b622532000c8fb11ca101c2a985dd0b1e0d0c000400b8052002c04b850700b2017428a888880bb13dc1958343052e013c0ce4059812e144c04640298016008c28388fd11d600a4293808c8053101c31e88850942132424a83c1051a0eac199866d068a1e7c00085cb0aa5002e011800b132600a444d8885013201a40044029812e008c02c8519001200a447340598016008c04b8059128a016e04c85190011016601180970a0e2a2c6b287971942355414588fc8047025c28b805900461964478888f06d60b0c005849509ee24bc1ac820300ce006202cc507113201544a64023812e141c01185171265008e180850700462a2c1b082a70c3e1f8a011c3010a0e220c01181328033230c00c88cf00af145c04b400b8ade002a00cc097003222f428a88c280331e4c33488c30032002428c809680a73cf4028c297000e013e2a9804f016101361a98168808f02644334045847a1232021c63f0ca10106301813e807f16d405c403d8c7e026a01dc623070500de6608470806b04741b140338c7e10da015c1a90011008e46888e50656220a00dc2b914dd004e09b813d093a))) (q (ReplayFast.packedGroup 6 0x14c0024003803e00e4000c553012e000414b80030016009c11a81151776008c00480110cba003c009831b001a09a41308281003a001a009c2af06160ac400981f1000e0082008cfc9176a004200ec0091f9218fc008865d00ba09c4144813d024e0104130401180760604158813680170004001811517760da45da81a68007000400180991cc6025c1b48bbb052e008c80d800b061e0094019400b8cce08d431f8315001a099c1308007009e0072001c001004e2eec14b80231cb2000c32e830d06261e6c008800f00161a9c439400f822a0a5c731837f1839002e130800b001d004611a863f0182001c2e4805f1d8637d404a83951c51002e31f82d1003a1a9c0044003800239645dd879b0016000c003802a80170074015400180460a3c000801102f6009c31f8b8d055a332468f81471e860c341898be7005e012401e804b00850006008817b004e18fc005865d0512025c02182df0002107c0034001800e09c4000400b82f6002c0324011806e019c011809906d2025c0228db9000230fc008805b06a6145446a4045812e026401180190b5a39843cf8749025e141446a40378012025c04c802d0a2a00da013c0270cc5008e6f2804700ce02ec02280990046125414c83590bbe19f2011c0610045011e02c80550132011a022c045123d015612f8534808b008c008804500ce01a404b40458046184432387971906025c048894e80830b4400e40258cc618a4333859d1e86009404b804504c2398c23f8c210082041426e40458c7a06bc0128f430cce007424a82d10b1213dc3328cdf0982080c57f878307e201f2020c60b093a37047f2402597ba007a002c0110009000e7a18667004a2bc402089af000626ea020caf1008205d2001cf43074e009431e8327096e000a012c6671e8618f419381af008a399401283ad075e15e2012cf43035e199c31e8327008a166c2c68057087a0094332800f00a9015e71f8e0309fa131a022c0451c0e10fa022c58d039612e4012c00902f6266c6fa8175000e20340128f43035e199c331858d0b3a166c19381730112010433283db008a10e425983af06b210347ca8000808b19940bd8d1f082612842128e63074e2db416480651bfa0b3c0e88b2702460f9c3158e7100c63cb410985511dbd010625f84b5087e0e9c0fd4025807205ec045817480431a9c0b88cc91cb20102008c01f065e006401080090aa601ac1b4806d0d26004449a88db125e3d5c6864011803e0cbc00c8021001201b4008806b06d2015c022401180220092036c31f003e0cbc00c802100120cc40358369064a0eac036831b02c60d242a9863f111e220c44d861f1c5a14a43d3888d0afe0b44445406d8042002400f8331065e00640358369046a08e411d888f11360824294888c80d736e4000829706e9013e13a843e809b16b42d58014803f013c01c809700c2007c01b806d0aa6008c04c802d006a11cc203806b002a15bc026803080db018406c406b8a8216ac1e7404f812e018402780830045013e030801b003e036401180170f5633842a9836d009e07bc2c84061812e018400f86490aa501860308827001201a604c85b680c3217c4a7405b911e08cc488401f812e016c084801f11f9016e475851511e1016677d887280ab002448a8533124d004631f83350021014e19a8018808f011c529842b149900060008058809f0004027404980022f8201fc001048900f6000898c8077000418e4039800219aa01bc001126500d600088e4806300044a4402d8002245a014c0011211008e000894c803b0004286401b8002254200ac0011285002e0098f4300de031a003c0010a1d000e22c811a8003000c000801b112d000e09280010036223c04b85170002006c44d4001802a001c04b80011236248482c85151219000603b8001002a001c005801b1256007447e8003002a002c495801d11fa239c24a8023055e24d400d890b080a16f44a7806b00522e944a54029802a24d431b86750aa5007600a800b1256125449a86370002025c00d863b060208bc19e8ea31216253c20285bd052201ac00e81c31295000600a800b003618ec016892b006200040148ea2806300b400a863b001624ac018828305a100c60168015121616f449a8405001624ac24a8637012e006c148806b006208bc00e894b09ee3aa2018c02d002a18ec005815d125500b604b800b005a023449183371d462404493805b007100b604b85a720a20a0a00ac65900ae00c2001c0011d461254261840d000600da003c015012e00b4334803100ce001c28b817b0826253c47e8291045e0c8c28a821911ce090438186df19c2094c71d85910aa5005601a800b005a006c33480550062025c03380070b8a18ec00a83370552370c0e6851712aa0a5c09d81610336138c0218515083e2464229824a802b00b43348031012e128400c80730a2e253c00a88e70ade154c01d894a806b00b43348031012e145c005802d003619a402a863b09420e4c052862d04ba01cc00c894f11ce0a4417882971851001e0038035003619a41114035800e00c600d8070800f00d404b85170062001c4a78291129616f42028637003a08ac2a94007800e1284334850b00a500c600384a100620edc003803105520cdc01a80970a2e00f42b7816102c63f143a78739128a00fc25481c9021601b201ec00b1255) (q (ReplayFast.packedGroup 2 0x141402940078012007c001800700a1002600f80010006014411a85530c7e006c00b828f0f561d2400485c9001600c4665856f005a013409780968017007c000801b002e1ea43798035000601442a988110afa005434980188013007c000801b002e1eac3a48553051e174c01f80290bd211dc04b4007818a) (ReplayFast.packedGroup 0 0x230006007c000855300a2002400388e7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23095 : (runProg 6 (evenMask 217) (s23095,get4 s23095 0) p23095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h47 h64 h78 h87 h91 h96 h109 h112 h116 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4182,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R (R Z5486 u91 91) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R Z7342 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z180 1),(R (R Z4752 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,Z5998,Z1146,Z1146⟩,(R Z2078 u112 112),Z3352⟩,⟨⟨(R u65 Z427 65),(R (R Z4840 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z6474,Z1447,Z1447⟩,(R Z2290 u112 112),Z3593⟩,⟨⟨(R u16 Z708 16),Z5127,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6877 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u53 Z2725 53),Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4330 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5586,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1954,Z7572,Z1954,Z1954⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4770 u14 14) u78 78) u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),Z6122,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2136,Z3413⟩,⟨⟨(R Z491 u78 78),(R (R Z4867 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1501 32),Z6533,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u47 Z2409 47),Z3642⟩,⟨⟨(R Z752 u80 80),(R (R Z5208 u87 87) u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1735,(R Z6970 u64 64),Z1735,Z1735⟩,(R u117 Z2748 117),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4574 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R (R Z5764 u109 109) u120 120),Z1082,Z1082⟩,⟨Z1977,(R Z7659 u64 64),Z1977,Z1977⟩,Z3158⟩,⟨⟨(R Z328 u87 87),(R (R Z4790 u14 14) u78 78),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1310,Z6214,Z1310,Z1310⟩,(R Z2183 u122 122),Z3470⟩,⟨⟨Z546,(R (R (R Z4890 u14 14) u78 78) u120 120),Z546,Z546⟩,⟨(R (R Z1549 u78 78) u96 96),Z6570,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3726⟩,⟨⟨(R u65 Z849 65),(R (R Z5290 u87 87) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z7048,Z1782,Z1782⟩,(R u117 Z2785 117),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4733 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z5842 u112 112),Z1113,Z1113⟩,⟨Z2026,(R (R Z7729 u46 46) u64 64),Z2026,Z2026⟩,(R Z3259 u123 123)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1347,(R Z6398 u64 64),Z1347,Z1347⟩,(R Z2239 u123 123),Z3534⟩,⟨⟨(R u68 Z592 68),(R Z5022 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,(R Z6686 u64 64),Z1566,Z1566⟩,Z2613,Z3780⟩,⟨⟨Z911,(R Z5397 u112 112),Z911,Z911⟩,⟨(R u4 Z1825 4),Z7179,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2844 117),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4206 u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R (R Z5505 u91 91) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R (R Z7394 u46 46) u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z206 65),(R (R Z4757 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z6034,Z1182,Z1182⟩,(R (R Z2082 u112 112) u120 120),Z3359⟩,⟨⟨Z436,(R (R Z4847 u14 14) u78 78),Z436,Z436⟩,⟨Z1473,(R Z6491 u64 64),Z1473,Z1473⟩,(R (R Z2395 u109 109) u112 112),Z3614⟩,⟨⟨(R u47 (R u16 Z712 16) 47),(R Z5144 u120 120),(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨Z1680,Z6906,Z1680,Z1680⟩,(R u53 Z2735 53),Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4362 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5687 u112 112),Z1023,Z1023⟩,⟨Z1963,Z7633,Z1963,Z1963⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R Z276 u78 78),(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2161 u46 46),Z3420⟩,⟨⟨Z514,(R (R Z4874 u14 14) u78 78),Z514,Z514⟩,⟨Z1507,Z6540,Z1507,Z1507⟩,(R u47 Z2413 47),Z3651⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z5251 u87 87) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1744,(R Z6978 u46 46),Z1744,Z1744⟩,Z2753,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4606 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z5792 u109 109) u120 120),Z1090,Z1090⟩,⟨(R u47 Z1986 47),(R Z7672 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z333 u87 87),(R (R Z4794 u14 14) u78 78),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1319,Z6254,Z1319,Z1319⟩,Z2189,Z3488⟩,⟨⟨(R u4 Z555 4),(R (R Z4896 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z6606,Z1553,Z1553⟩,(R u121 (R u117 Z2538 117) 121),Z3732⟩,⟨⟨Z864,(R Z5305 u87 87),Z864,Z864⟩,⟨Z1790,Z7107,Z1790,Z1790⟩,(R u117 Z2789 117),(R (R Z4006 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4737 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z5852 u112 112),Z1117,Z1117⟩,⟨Z2030,(R Z7758 u64 64),Z2030,Z2030⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z373 68),(R (R Z4814 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,Z6412,Z1363,Z1363⟩,Z2243,Z3540⟩,⟨⟨(R Z621 u14 14),(R Z5035 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1595,Z6725,Z1595,Z1595⟩,(R u116 Z2645 116),Z3787⟩,⟨⟨Z916,(R Z5402 u112 112),Z916,Z916⟩,⟨(R u4 Z1836 4),Z7229,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2883 u64 64),(R (R Z4047 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4230 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z5538 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),(R Z7508 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),Z6058,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u57 Z2097 57),Z3376⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4851 u14 14) u78 78) u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1481,Z6496,Z1481,Z1481⟩,(R (R Z2400 u78 78) u112 112),Z3625⟩,⟨⟨Z716,(R Z5177 u112 112),Z716,Z716⟩,⟨(R u65 Z1698 65),Z6910,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2739 117),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5713 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z7644,Z1968,Z1968⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z281,(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z6166 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2166,Z3427⟩,⟨⟨Z523,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z523,Z523⟩,⟨(R u32 Z1515 32),Z6546,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u47 Z2417 47),Z3677⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z5261 u87 87) u112 112),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1760,(R Z7000 u64 64),Z1760,Z1760⟩,(R u53 Z2757 53),(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4666 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R Z5813 u120 120),Z1098,Z1098⟩,⟨Z2007,(R Z7678 u46 46),Z2007,Z2007⟩,(R Z3205 u122 122)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,Z6274,Z1326,Z1326⟩,Z2198,Z3495⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4903 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1557 32),Z6634,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2560,Z3741⟩,⟨⟨Z885,Z5338,Z885,Z885⟩,⟨Z1808,(R Z7117 u64 64),Z1808,Z1808⟩,(R u53 Z2809 53),(R (R (R Z4020 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,Z5914,Z1124,Z1124⟩,⟨Z2036,(R (R Z7793 u46 46) u64 64),Z2036,Z2036⟩,Z3323⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),(R Z6446 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2266 u60 60),Z3574⟩,⟨⟨(R Z646 u78 78),(R (R Z5066 u87 87) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6763 u64 64),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,(R u124 (R u116 Z2700 116) 124),Z3803⟩,⟨⟨Z926,(R Z5414 u120 120),Z926,Z926⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7239,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u57 Z2916 57),(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4254 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z7525,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2956 57)⟩,⟨⟨Z225,(R (R Z4766 u14 14) u78 78),Z225,Z225⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z6078,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,(R u121 Z2119 121),Z3385⟩,⟨⟨Z482,(R (R Z4858 u14 14) u78 78),Z482,Z482⟩,⟨Z1497,Z6510,Z1497,Z1497⟩,(R u47 Z2405 47),Z3635⟩,⟨⟨Z742,(R Z5188 u120 120),Z742,Z742⟩,⟨Z1723,Z6921,Z1723,Z1723⟩,(R u117 Z2743 117),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4526 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5733 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z7648 u46 46),Z1973,Z1973⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z306,(R (R Z4785 u14 14) u78 78),Z306,Z306⟩,⟨Z1299,Z6194,Z1299,Z1299⟩,Z2173,Z3443⟩,⟨⟨Z541,(R (R (R Z4884 u14 14) u78 78) u112 112),Z541,Z541⟩,⟨Z1535,(R Z6553 u46 46),Z1535,Z1535⟩,(R u47 Z2459 47),Z3710⟩,⟨⟨(R u1 Z819 1),(R (R Z5277 u87 87) u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1764,(R Z7026 u64 64),Z1764,Z1764⟩,(R u53 Z2761 53),(R (R (R Z3984 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4686,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,(R Z5830 u109 109),Z1104,Z1104⟩,⟨Z2016,Z7691,Z2016,Z2016⟩,Z3211⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1337 u122 122),Z6362,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2224,Z3505⟩,⟨⟨(R u68 Z580 68),(R Z5005 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1561 32),(R Z6669 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u116 Z2598 116),Z3763⟩,⟨⟨Z897,(R Z5369 u120 120),Z897,Z897⟩,⟨Z1816,(R Z7136 u64 64),Z1816,Z1816⟩,(R u53 Z2819 53),(R (R Z4026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,Z5982,Z1128,Z1128⟩,⟨Z2052,(R Z7833 u46 46),Z2052,Z2052⟩,Z3337⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u60 60),Z6456,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u124 Z2276 124),Z3581⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5087,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6828 u64 64),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R (R u116 Z2715 116) u120 120),Z3826⟩,⟨⟨Z940,(R (R Z5457 u91 91) u112 112),Z940,Z940⟩,⟨(R u68 Z1862 68),(R Z7282 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2922 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4190 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5492 u91 91) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u53 Z1877 53),(R Z7352 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1151,Z6006,Z1151,Z1151⟩,(R Z2079 u120 120),Z3353⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R Z6478 u46 46),Z1469,Z1469⟩,(R u47 Z2308 47),Z3594⟩,⟨⟨(R u47 (R u16 Z709 16) 47),Z5129,(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6901,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2726 53),Z3832⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4342 u91 91) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5657,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,(R Z7577 u64 64),Z1959,Z1959⟩,(R u57 Z3014 57)⟩,⟨⟨Z258,(R (R (R Z4773 u14 14) u78 78) u87 87),Z258,Z258⟩,⟨(R u57 Z1242 57),Z6126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2151,Z3415⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4868 u14 14) u78 78) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1502 32),Z6534,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u47 Z2410 47),Z3644⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z5220 u87 87) u91 91),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1736,Z6972,Z1736,Z1736⟩,(R u117 Z2749 117),Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4590 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,(R Z5766 u109 109),Z1084,Z1084⟩,⟨(R u47 Z1982 47),(R Z7663 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z329,(R (R (R Z4791 u14 14) u78 78) u109 109),Z329,Z329⟩,⟨Z1315,Z6238,Z1315,Z1315⟩,(R Z2185 u122 122),Z3471⟩,⟨⟨(R u4 Z548 4),(R (R Z4892 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6578,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3727⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5294 u87 87) u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z7086,Z1787,Z1787⟩,(R u117 Z2786 117),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4734 u14 14) u78 78) u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5845 u112 112),Z1114,Z1114⟩,⟨(R Z2027 u111 111),(R Z7740 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z6406,Z1349,Z1349⟩,(R (R Z2240 u111 111) u123 123),Z3536⟩,⟨⟨Z599,Z5028,Z599,Z599⟩,⟨Z1567,(R (R Z6698 u46 46) u64 64),Z1567,Z1567⟩,(R Z2634 u52 52),Z3782⟩,⟨⟨Z913,(R Z5398 u112 112),Z913,Z913⟩,⟨(R u4 Z1827 4),(R Z7184 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2846 117),(R (R Z4042 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4210 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z5521,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z7495,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z207 65),(R (R Z4758 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),Z6038,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2083,Z3372⟩,⟨⟨Z440,(R (R Z4848 u14 14) u78 78),Z440,Z440⟩,⟨Z1474,(R Z6492 u64 64),Z1474,Z1474⟩,(R (R (R Z2396 u78 78) u109 109) u112 112),Z3615⟩,⟨⟨(R u16 Z713 16),(R (R Z5168 u109 109) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u65 Z1689 65),Z6907,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),Z3841⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z5696,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1964,Z7634,Z1964,Z1964⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨Z277,(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),Z277,Z277⟩,⟨(R u121 Z1270 121),Z6146,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2162 u46 46),Z3422⟩,⟨⟨Z515,(R (R Z4875 u14 14) u78 78),Z515,Z515⟩,⟨Z1509,Z6541,Z1509,Z1509⟩,(R u47 Z2414 47),Z3672⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z5256 u87 87),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1746,(R Z6981 u64 64),Z1746,Z1746⟩,(R u53 Z2754 53),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4622 u109 109) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z5795 u109 109),Z1093,Z1093⟩,⟨(R u47 Z1992 47),Z7673,(R u47 Z1992 47),(R u47 Z1992 47)⟩,(R Z3183 u46 46)⟩,⟨⟨Z334,(R (R (R Z4795 u14 14) u78 78) u120 120),Z334,Z334⟩,⟨Z1320,Z6256,Z1320,Z1320⟩,(R u47 Z2194 47),Z3489⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4897 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1554 32),Z6610,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3733⟩,⟨⟨Z877,(R (R Z5308 u87 87) u120 120),Z877,Z877⟩,⟨Z1796,Z7108,Z1796,Z1796⟩,Z2806,(R (R Z4010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4739 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z5855,Z1118,Z1118⟩,⟨Z2032,(R Z7759 u46 46),Z2032,Z2032⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z379 68),(R (R Z4815 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z6414,Z1364,Z1364⟩,(R Z2263 u60 60),Z3543⟩,⟨⟨(R Z624 u14 14),(R Z5041 u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z6734,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,(R u116 Z2649 116),Z3789⟩,⟨⟨Z917,Z5406,Z917,Z917⟩,⟨(R u68 Z1848 68),Z7232,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2884 u52 52) u64 64),(R (R Z4048 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4238 u87 87) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5540,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R Z7511 u64 64),Z1924,Z1924⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z214 65),(R (R Z4762 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),Z6061,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u57 Z2100 57),Z3378⟩,⟨⟨Z464,(R (R (R Z4852 u14 14) u78 78) u112 112),Z464,Z464⟩,⟨Z1485,Z6498,Z1485,Z1485⟩,(R u47 Z2402 47),Z3629⟩,⟨⟨(R u47 Z718 47),(R Z5179 u120 120),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u65 Z1700 65),Z6912,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4414,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5721 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1970,Z7645,Z1970,Z1970⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z290,(R (R (R Z4782 u14 14) u78 78) u87 87),Z290,Z290⟩,⟨(R Z1282 u91 91),Z6170,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2167,Z3428⟩,⟨⟨Z526,(R (R (R Z4881 u14 14) u78 78) u109 109),Z526,Z526⟩,⟨Z1518,Z6549,Z1518,Z1518⟩,(R u47 Z2419 47),Z3692⟩,⟨⟨Z811,(R Z5263 u87 87),Z811,Z811⟩,⟨Z1761,(R Z7005 u46 46),Z1761,Z1761⟩,(R u53 Z2758 53),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4669 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1100,Z1100⟩,⟨Z2009,(R Z7681 u64 64),Z2009,Z2009⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,Z6354,Z1328,Z1328⟩,(R u47 Z2207 47),Z3498⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4904 u87 87),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 Z1558 32),(R Z6638 u46 46),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R Z2581 u52 52),Z3750⟩,⟨⟨Z887,Z5339,Z887,Z887⟩,⟨Z1813,Z7119,Z1813,Z1813⟩,(R u53 Z2810 53),(R (R (R Z4022 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,Z5958,Z1125,Z1125⟩,⟨Z2038,(R Z7804 u46 46),Z2038,Z2038⟩,Z3331⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,Z6450,Z1396,Z1396⟩,(R Z2267 u60 60),Z3575⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5071 u87 87),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z6805 u64 64),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,(R u124 (R u116 Z2701 116) 124),Z3806⟩,⟨⟨Z928,Z5417,Z928,Z928⟩,⟨(R u68 Z1857 68),(R Z7247 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2917 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5564 u109 109),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R Z1948 u46 46),(R Z7530 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3010 57)⟩,⟨⟨Z228,(R (R Z4767 u14 14) u78 78),Z228,Z228⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z6098 u64 64),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,(R u121 Z2123 121),Z3386⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4860 u14 14) u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,Z6514,Z1498,Z1498⟩,(R u47 Z2406 47),Z3637⟩,⟨⟨Z743,(R Z5189 u120 120),Z743,Z743⟩,⟨Z1726,Z6923,Z1726,Z1726⟩,(R u117 Z2744 117),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5734 u112 112) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z7651 u64 64),Z1974,Z1974⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z311,(R (R Z4787 u14 14) u78 78),Z311,Z311⟩,⟨Z1300,Z6202,Z1300,Z1300⟩,Z2175,Z3445⟩,⟨⟨(R Z543 u91 91),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1544,(R Z6565 u64 64),Z1544,Z1544⟩,(R u47 (R u16 Z2461 16) 47),Z3712⟩,⟨⟨(R u65 Z840 65),(R (R Z5278 u87 87) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z7030 u64 64),Z1765,Z1765⟩,(R u53 Z2762 53),(R (R Z3986 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4714 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R (R Z5833 u109 109) u120 120),Z1105,Z1105⟩,⟨Z2022,(R Z7696 u64 64),Z2022,Z2022⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R Z1338 u122 122),Z6370,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2230,Z3527⟩,⟨⟨(R u68 Z581 68),(R Z5008 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),(R Z6670 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u116 Z2599 116),Z3775⟩,⟨⟨Z899,(R Z5375 u112 112),Z899,Z899⟩,⟨Z1817,(R Z7162 u64 64),Z1817,Z1817⟩,(R u53 Z2821 53),(R (R Z4029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4749 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,Z5989,Z1134,Z1134⟩,⟨Z2055,(R Z7836 u64 64),Z2055,Z2055⟩,Z3339⟩,⟨⟨(R u65 Z421 65),(R (R Z4824 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1435 124),Z6458,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u124 Z2278 124),Z3586⟩,⟨⟨Z705,(R Z5100 u91 91),Z705,Z705⟩,⟨(R u32 Z1617 32),(R Z6838 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2721 53),Z3827⟩,⟨⟨Z941,(R (R Z5460 u91 91) u120 120),Z941,Z941⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7333,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u57 Z2927 57),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4194 u87 87) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5501 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u53 Z1879 53),(R Z7361 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z186 1),(R (R Z4754 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,Z6010,Z1153,Z1153⟩,(R (R Z2080 u112 112) u120 120),Z3355⟩,⟨⟨(R u65 Z430 65),(R (R Z4844 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,(R Z6489 u64 64),Z1470,Z1470⟩,(R Z2320 u46 46),Z3596⟩,⟨⟨(R u16 Z710 16),Z5133,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1659,Z6904,Z1659,Z1659⟩,(R u53 Z2729 53),Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4346 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z5670,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1961,(R Z7596 u64 64),Z1961,Z1961⟩,(R u57 Z3015 57)⟩,⟨⟨Z264,(R (R (R Z4774 u14 14) u78 78) u87 87),Z264,Z264⟩,⟨(R u57 Z1244 57),Z6129,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2157 u46 46),Z3417⟩,⟨⟨Z493,(R (R (R Z4869 u14 14) u78 78) u112 112),Z493,Z493⟩,⟨(R u32 Z1504 32),Z6537,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u47 Z2411 47),Z3645⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5234 u87 87),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1738,Z6973,Z1738,Z1738⟩,(R u117 Z2751 117),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4594 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5781,Z1087,Z1087⟩,⟨Z1984,(R Z7666 u64 64),Z1984,Z1984⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z330 u87 87),(R (R (R Z4792 u14 14) u78 78) u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1316,Z6246,Z1316,Z1316⟩,(R Z2186 u122 122),Z3472⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4893 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R Z1551 u78 78),(R Z6598 u64 64),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u57 (R u53 Z2524 53) 57),Z3729⟩,⟨⟨(R u65 Z854 65),(R (R Z5296 u87 87) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z7087,Z1788,Z1788⟩,(R u117 Z2787 117),(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4735 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z5846 u112 112),Z1115,Z1115⟩,⟨(R Z2028 u111 111),(R Z7747 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,Z6409,Z1358,Z1358⟩,(R (R Z2241 u111 111) u123 123),Z3538⟩,⟨⟨Z615,(R (R Z5029 u109 109) u112 112),Z615,Z615⟩,⟨Z1568,Z6719,Z1568,Z1568⟩,(R Z2635 u52 52),Z3784⟩,⟨⟨Z914,(R (R Z5399 u112 112) u120 120),Z914,Z914⟩,⟨(R u4 Z1831 4),(R Z7187 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R Z2880 u52 52) u64 64),(R (R Z4044 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4214 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5525 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z7502,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z208 65),(R (R Z4759 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,Z6050,Z1186,Z1186⟩,(R u57 Z2086 57),Z3373⟩,⟨⟨Z450,(R (R Z4849 u14 14) u78 78),Z450,Z450⟩,⟨Z1476,Z6493,Z1476,Z1476⟩,(R (R (R Z2397 u78 78) u109 109) u112 112),Z3619⟩,⟨⟨(R u47 (R u16 Z714 16) 47),(R (R Z5174 u112 112) u120 120),(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨(R u65 Z1692 65),Z6908,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4367 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),Z5700,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1965,Z7637,Z1965,Z1965⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4778 u14 14) u78 78) u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1271 121),Z6150,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2163,Z3424⟩,⟨⟨Z517,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z517,Z517⟩,⟨(R u32 Z1511 32),Z6542,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u47 Z2415 47),Z3674⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z5259 u87 87),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1749,Z6983,Z1749,Z1749⟩,(R u53 Z2755 53),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4634 u109 109) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1095,(R (R Z5798 u112 112) u120 120),Z1095,Z1095⟩,⟨(R u47 Z1995 47),(R Z7674 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3200⟩,⟨⟨(R u4 Z335 4),(R (R Z4797 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1322,Z6262,Z1322,Z1322⟩,(R u47 Z2195 47),Z3491⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1555 32),(R Z6614 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3735⟩,⟨⟨Z879,(R (R Z5309 u87 87) u120 120),Z879,Z879⟩,⟨Z1802,Z7112,Z1802,Z1802⟩,(R u53 Z2807 53),(R (R Z4016 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4740 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,Z5856,Z1119,Z1119⟩,⟨Z2033,(R Z7762 u64 64),Z2033,Z2033⟩,Z3317⟩,⟨⟨(R Z384 u80 80),(R (R Z4816 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1367,Z6418,Z1367,Z1367⟩,Z2264,Z3568⟩,⟨⟨Z637,(R Z5063 u87 87),Z637,Z637⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z6740,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,(R Z2665 u123 123),Z3792⟩,⟨⟨Z919,Z5407,Z919,Z919⟩,⟨(R u68 Z1851 68),(R Z7234 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z2885 u52 52) u64 64),(R Z4054 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4246 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5549,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z7513,Z1931,Z1931⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z218 65),(R (R Z4763 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6062,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R u121 Z2112 121),Z3382⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4855 u14 14) u78 78) u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1495,Z6502,Z1495,Z1495⟩,(R u47 Z2403 47),Z3632⟩,⟨⟨(R u47 Z721 47),Z5185,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1706,(R Z6913 u46 46),Z1706,Z1706⟩,(R u117 Z2741 117),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4498 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5728 u109 109) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,Z7646,Z1971,Z1971⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z302,(R (R (R Z4783 u14 14) u78 78) u87 87),Z302,Z302⟩,⟨Z1288,Z6184,Z1288,Z1288⟩,Z2169,Z3430⟩,⟨⟨Z532,(R (R (R Z4882 u14 14) u78 78) u109 109),Z532,Z532⟩,⟨Z1531,Z6550,Z1531,Z1531⟩,(R u47 Z2420 47),Z3696⟩,⟨⟨(R u1 Z814 1),(R (R Z5264 u87 87) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z7008 u64 64),Z1762,Z1762⟩,(R u53 Z2759 53),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4671 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1102,(R (R Z5822 u109 109) u112 112),Z1102,Z1102⟩,⟨Z2010,(R (R Z7684 u46 46) u64 64),Z2010,Z2010⟩,(R Z3207 u122 122)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1331,Z6358,Z1331,Z1331⟩,Z2217,Z3501⟩,⟨⟨(R u4 Z566 4),(R Z4935 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1559 32),Z6654,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R Z2582 u52 52),Z3753⟩,⟨⟨Z888,Z5362,Z888,Z888⟩,⟨Z1814,(R Z7127 u64 64),Z1814,Z1814⟩,(R u53 Z2817 53),(R (R (R Z4023 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4745 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,Z5966,Z1126,Z1126⟩,⟨Z2042,(R Z7807 u64 64),Z2042,Z2042⟩,Z3333⟩,⟨⟨(R u1 Z398 1),(R (R Z4820 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),Z6453,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2268 u60 60),Z3577⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5072 u87 87),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6819,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,(R u124 (R u116 Z2706 116) 124),Z3808⟩,⟨⟨Z935,(R (R Z5424 u91 91) u112 112),Z935,Z935⟩,⟨(R u68 Z1859 68),(R Z7256 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2918 57),(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4314 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z5570 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),(R Z7556 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4768 u14 14) u78 78) u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6100 u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u121 Z2125 121),Z3390⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4861 u14 14) u78 78) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1499,(R Z6518 u46 46),Z1499,Z1499⟩,(R u47 Z2407 47),Z3639⟩,⟨⟨Z745,(R Z5206 u87 87),Z745,Z745⟩,⟨Z1729,(R Z6931 u64 64),Z1729,Z1729⟩,(R u117 Z2745 117),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4546,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z5743 u120 120),Z1076,Z1076⟩,⟨Z1975,Z7654,Z1975,Z1975⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z316,(R (R Z4788 u14 14) u78 78),Z316,Z316⟩,⟨Z1302,Z6206,Z1302,Z1302⟩,Z2177,Z3446⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4887 u14 14) u78 78) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6566 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u47 (R u16 Z2463 16) 47),Z3713⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5285 u87 87) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R (R Z7033 u46 46) u64 64),Z1770,Z1770⟩,(R u53 Z2763 53),(R (R Z3987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4718 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5834 u109 109) u120 120),Z1108,Z1108⟩,⟨(R Z2024 u111 111),(R Z7704 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3246⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R Z1339 u122 122),Z6378,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R Z2236 u111 111) u123 123),Z3530⟩,⟨⟨(R u68 Z586 68),(R Z5017 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1564,(R Z6671 u64 64),Z1564,Z1564⟩,(R u116 Z2602 116),Z3776⟩,⟨⟨Z901,Z5381,Z901,Z901⟩,⟨Z1818,Z7176,Z1818,Z1818⟩,(R u53 Z2822 53),(R (R Z4032 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z4750 u14 14) u78 78),Z175,Z175⟩,⟨Z1135,Z5990,Z1135,Z1135⟩,⟨Z2060,(R (R Z7839 u46 46) u64 64),Z2060,Z2060⟩,Z3341⟩,⟨⟨(R u65 Z422 65),(R (R Z4825 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1436 124),Z6462,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u124 Z2282 124),Z3589⟩,⟨⟨(R u16 Z706 16),(R Z5108 u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z6847 u64 64),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R u53 Z2722 53),Z3828⟩,⟨⟨Z947,(R Z5471 u91 91),Z947,Z947⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7337,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u57 Z2928 57),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4198 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5504 u91 91) u120 120),Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z7387 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z202 65),(R (R Z4756 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,(R Z6026 u64 64),Z1154,Z1154⟩,(R (R Z2081 u112 112) u120 120),Z3357⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R Z6490 u64 64),Z1471,Z1471⟩,Z2391,Z3613⟩,⟨⟨(R u16 Z711 16),(R Z5141 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u1 Z1663 1),Z6905,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4354 u91 91) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z5685 u109 109),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1962,(R Z7622 u64 64),Z1962,Z1962⟩,(R Z3024 u60 60)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4775 u14 14) u78 78) u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),Z6130,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2158 u46 46),Z3418⟩,⟨⟨Z512,(R (R (R Z4872 u14 14) u78 78) u120 120),Z512,Z512⟩,⟨Z1505,Z6538,Z1505,Z1505⟩,(R u47 Z2412 47),Z3647⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5247 u87 87),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1743,Z6976,Z1743,Z1743⟩,(R u117 Z2752 117),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4596 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z5789 u109 109) u112 112),Z1088,Z1088⟩,⟨(R u47 Z1985 47),(R Z7669 u46 46),(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z332 u87 87),(R (R Z4793 u14 14) u78 78),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1317,Z6253,Z1317,Z1317⟩,(R Z2188 u122 122),Z3475⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6602,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3730⟩,⟨⟨Z859,(R Z5301 u87 87),Z859,Z859⟩,⟨Z1789,(R Z7091 u46 46),Z1789,Z1789⟩,(R u117 Z2788 117),(R (R Z3996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R Z5849 u112 112) u120 120),Z1116,Z1116⟩,⟨(R Z2029 u111 111),(R Z7753 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1362,Z6410,Z1362,Z1362⟩,Z2242,Z3539⟩,⟨⟨(R Z620 u14 14),(R (R Z5032 u109 109) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1571,Z6721,Z1571,Z1571⟩,Z2639,Z3786⟩,⟨⟨Z915,(R Z5401 u112 112),Z915,Z915⟩,⟨(R u4 Z1833 4),Z7228,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R Z2881 u52 52) u64 64),(R (R Z4046 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4226 u87 87) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z5535 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z7506,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),Z6054,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u57 Z2089 57),Z3375⟩,⟨⟨(R Z461 u14 14),(R (R Z4850 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1479,Z6494,Z1479,Z1479⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3620⟩,⟨⟨(R u47 (R u16 Z715 16) 47),(R Z5176 u112 112),(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨(R u65 Z1694 65),Z6909,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2738 117),Z3856⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5704 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R Z7642 u64 64),Z1966,Z1966⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4779 u14 14) u78 78) u87 87),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1279 121),(R Z6154 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2164,Z3425⟩,⟨⟨Z518,(R (R (R Z4877 u14 14) u78 78) u109 109),Z518,Z518⟩,⟨(R u32 Z1513 32),Z6545,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u47 Z2416 47),Z3675⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z5260 u87 87) u109 109),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1755,(R Z6991 u64 64),Z1755,Z1755⟩,(R u53 Z2756 53),(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4658 u112 112) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1097,(R Z5801 u112 112),Z1097,Z1097⟩,⟨Z2004,(R Z7677 u64 64),Z2004,Z2004⟩,Z3204⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4798 u14 14) u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1325,Z6270,Z1325,Z1325⟩,(R u47 Z2196 47),Z3493⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1556 32),(R Z6626 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3737⟩,⟨⟨Z882,(R Z5325 u91 91),Z882,Z882⟩,⟨Z1803,(R Z7114 u46 46),Z1803,Z1803⟩,(R u53 Z2808 53),(R (R (R Z4018 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4741 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,Z5868,Z1123,Z1123⟩,⟨Z2035,(R (R Z7765 u46 46) u64 64),Z2035,Z2035⟩,Z3319⟩,⟨⟨Z387,(R (R Z4817 u14 14) u78 78),Z387,Z387⟩,⟨Z1394,Z6426,Z1394,Z1394⟩,(R Z2265 u60 60),Z3572⟩,⟨⟨Z639,(R (R Z5065 u87 87) u109 109),Z639,Z639⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6747 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u124 (R u116 Z2694 116) 124),Z3801⟩,⟨⟨Z922,Z5410,Z922,Z922⟩,⟨(R u68 Z1853 68),(R Z7237 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2914 57),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4250 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5557,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z7522,Z1937,Z1937⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z6070,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,(R u121 Z2117 121),Z3384⟩,⟨⟨Z476,(R (R Z4857 u14 14) u78 78),Z476,Z476⟩,⟨Z1496,Z6506,Z1496,Z1496⟩,(R u47 Z2404 47),Z3633⟩,⟨⟨(R u47 Z723 47),Z5186,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1712,(R Z6916 u64 64),Z1712,Z1712⟩,(R u117 Z2742 117),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4506,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5732 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1972,Z7647,Z1972,Z1972⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z303,(R (R (R Z4784 u14 14) u78 78) u91 91),Z303,Z303⟩,⟨Z1294,Z6193,Z1294,Z1294⟩,Z2171,Z3441⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4883 u14 14) u78 78) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1533,Z6552,Z1533,Z1533⟩,(R u47 Z2426 47),Z3707⟩,⟨⟨(R u1 Z817 1),(R Z5275 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z7021 u64 64),Z1763,Z1763⟩,(R u53 Z2760 53),(R (R (R Z3982 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4678 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1103,(R (R Z5828 u109 109) u120 120),Z1103,Z1103⟩,⟨Z2013,Z7688,Z2013,Z2013⟩,(R Z3209 u122 122)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1336 u122 122),Z6361,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2219,Z3503⟩,⟨⟨(R u68 Z574 68),(R Z4964 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1560 32),(R Z6658 u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2585,Z3756⟩,⟨⟨Z895,(R Z5366 u112 112),Z895,Z895⟩,⟨Z1815,Z7128,Z1815,Z1815⟩,(R u53 Z2818 53),(R (R (R Z4024 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4746 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,Z5974,Z1127,Z1127⟩,⟨Z2044,(R Z7822 u64 64),Z2044,Z2044⟩,Z3335⟩,⟨⟨(R u65 Z415 65),(R (R Z4821 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1405 32),Z6454,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u124 Z2271 124),Z3579⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5086,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6823,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R u124 (R u116 Z2707 116) 124),Z3823⟩,⟨⟨Z938,(R Z5452 u91 91),Z938,Z938⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7261 u46 46),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u57 Z2920 57),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4322 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z5583 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,Z7568,Z1952,Z1952⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z250 u14 14),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,(R Z2131 u109 109),Z3412⟩,⟨⟨Z490,(R (R (R Z4864 u14 14) u78 78) u120 120),Z490,Z490⟩,⟨Z1500,(R Z6530 u64 64),Z1500,Z1500⟩,(R u47 Z2408 47),Z3641⟩,⟨⟨Z748,(R Z5207 u87 87),Z748,Z748⟩,⟨Z1734,Z6953,Z1734,Z1734⟩,(R u117 Z2747 117),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4566,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R Z5748 u120 120),Z1079,Z1079⟩,⟨Z1976,(R Z7656 u46 46),Z1976,Z1976⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z322,(R (R Z4789 u14 14) u78 78),Z322,Z322⟩,⟨Z1305,Z6210,Z1305,Z1305⟩,Z2180,Z3469⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4888 u14 14) u78 78) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1548 u96 96),(R Z6568 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u16 Z2472 16),Z3725⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z7042,Z1773,Z1773⟩,(R u117 Z2784 117),(R (R Z3988 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4730,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R Z5841 u112 112),Z1110,Z1110⟩,⟨(R Z2025 u111 111),(R Z7722 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1340 u122 122),Z6382,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2238 u111 111) u123 123),Z3531⟩,⟨⟨(R u68 Z587 68),(R Z5021 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1565,(R Z6674 u46 46),Z1565,Z1565⟩,(R Z2611 u122 122),Z3778⟩,⟨⟨Z908,(R (R Z5393 u109 109) u120 120),Z908,Z908⟩,⟨(R u4 Z1822 4),Z7177,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2843 117),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,Z5992,Z1137,Z1137⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7845 u46 46) u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R (R Z4838 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6470,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u124 Z2284 124),Z3591⟩,⟨⟨(R u16 Z707 16),Z5113,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z6873 u64 64),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R u53 Z2724 53),Z3829⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1871,(R Z7339 u46 46),Z1871,Z1871⟩,(R u57 Z2929 57),(R Z4174 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23095 ok23095)
