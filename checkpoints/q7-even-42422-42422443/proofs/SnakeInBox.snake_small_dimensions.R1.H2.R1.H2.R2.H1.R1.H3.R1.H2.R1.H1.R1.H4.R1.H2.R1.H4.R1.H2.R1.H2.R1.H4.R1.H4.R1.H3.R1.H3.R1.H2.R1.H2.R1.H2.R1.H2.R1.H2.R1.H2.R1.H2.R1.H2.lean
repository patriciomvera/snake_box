import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s15044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1044959921273897028) (lf 155653) (lf 155653)) (lf 9076626847213796245654) (lf 1859755) (lf 125353251864628)) (node (node (lf 13758472331) (lf 972881983183716374) (lf 13758472331) (lf 13758472331)) (lf 15638012103) (lf 2023635) (lf 918829989548884014)) (node (node (lf 14564139161) (lf 972891881472720976) (lf 14564139161) (lf 14564139161)) (lf 14698569875) (lf 17249059056) (lf 1026920778652483638)) (node (lf 15637749927) (lf 139652943790294) (lf 3391835) (lf 1035953266943115364))) (node (node (node (lf 1597587) (lf 720657313635139596) (lf 1597587) (lf 1597587)) (lf 1414197357163462682) (lf 1957999) (lf 8926462010)) (node (node (lf 9731956877) (lf 792723705108496420) (lf 9731956877) (lf 9731956877)) (lf 14698504331) (lf 2007268) (lf 981884780365135924)) (node (node (lf 1810593) (lf 1153043564893814872) (lf 1810593) (lf 1810593)) (lf 9076798002144061571270) (lf 3211535) (lf 1080981565829988410)) (node (lf 1450149) (lf 134705543946405) (lf 3408241) (lf 124807724097604))) (node (node (node (lf 1171591) (lf 999887087736700942) (lf 1171591) (lf 1171591)) (lf 14161600707) (lf 1958063) (lf 119855828107354)) (node (node (lf 14161207443) (lf 120960775880792) (lf 14161207443) (lf 14161207443)) (lf 14027382927) (lf 16577650871) (lf 117656066375732)) (node (lf 88255274414891845003001860) (lf 119311374549144) (lf 3227943) (lf 963882478497087564)) (node (lf 96218744414351) (lf 66527500754985) (lf 3219847) (lf 124805308432410))) (node (node (node (lf 1384601) (lf 140748226986004) (lf 1384601) (lf 1384601)) (lf 15503909063) (lf 9445818464106941382832) (lf 95661404356654)) (node (node (lf 963870385950048390) (lf 1153043561538371622) (lf 963870385950048390) (lf 963870385950048390)) (lf 7583965261) (lf 208915598884972) (lf 1080963973643714614)) (node (lf 8486322021408760414342) (lf 14832845004) (lf 3440961) (lf 1026938370838528086)) (node (lf 12282388627) (lf 892971) (lf 95666437521454) (lf 1022424878559035428)))) (node (node (node (node (lf 286739) (lf 124809335406672) (lf 286739) (lf 286739)) (lf 8120639543) (lf 1941613) (lf 8053489671)) (node (node (lf 3154255887) (lf 8191327228716233981974) (lf 3154255887) (lf 3154255887)) (lf 14564335817) (lf 1859795) (lf 963865985822670894)) (node (node (lf 14698111115) (lf 140752388079710) (lf 14698111115) (lf 14698111115)) (lf 1531287650886631444) (lf 3514795) (lf 1080963974181027894)) (node (lf 12416589993) (lf 23623090256) (lf 3375457) (lf 1144039658134372452))) (node (node (node (lf 172037) (lf 1153030365653811212) (lf 172037) (lf 172037)) (lf 140200551833775) (lf 8523735143) (lf 112159246712908)) (node (node (lf 11879456909) (lf 104465417109552) (lf 11879456909) (lf 11879456909)) (lf 114912724082829) (lf 8121147479) (lf 100063880069172)) (node (lf 6375563279) (lf 9076798002144061472918) (lf 3277077) (lf 1035947767908483130)) (node (lf 1062946280492531852) (lf 108203214782563847118798918) (lf 3359091) (lf 124805308334094))) (node (node (node (lf 79791760605869320014184452) (lf 1153022669206519822) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 125907571876035) (lf 13577312605488510992432) (lf 1080990363466727526)) (node (node (lf 1220629) (lf 140752387833950) (lf 1220629) (lf 1220629)) (lf 14966939847) (lf 13872496543863466164312) (lf 1144034160575987764)) (node (lf 1368103) (lf 12765696389844702937114) (lf 3424567) (lf 8486529206778466173004)) (node (lf 1450033) (lf 132506789404873) (lf 3441021) (lf 124806382223408))) (node (node (node (lf 1006739467) (lf 792721505414152214) (lf 1006739467) (lf 1006739467)) (lf 5436416071) (lf 958515) (lf 7896026214343152943150)) (node (node (lf 5972893719) (lf 140750240481328) (lf 5972893719) (lf 5972893719)) (lf 16174948557) (lf 1720444884832141422) (lf 8412634131997808754742)) (node (lf 2751782949) (lf 778331) (lf 3260743) (lf 1080981566635507798)) (node (lf 1499191) (lf 811051) (lf 981880385338818606) (lf 140752723427366)))) (node (node (node (node (lf 1204357) (lf 120960775381080) (lf 1204357) (lf 1204357)) (lf 94300641405253634983526424) (lf 7315693645) (lf 139647037456436)) (node (node (lf 783705509597364358) (lf 1153043560464629782) (lf 783705509597364358) (lf 783705509597364358)) (lf 6107537483) (lf 8389599349) (lf 9371981913024715604014)) (node (node (lf 14832378011) (lf 8560262136579375169606) (lf 14832378011) (lf 14832378011)) (lf 48934106488855) (lf 3211529) (lf 1144014369366933558)) (node (lf 1400875) (lf 1876195) (lf 3514795) (lf 9372026979807314968678))) (node (node (node (lf 1220741) (lf 990874390923231246) (lf 1220741) (lf 1220741)) (lf 139650796011694) (lf 17114734831) (lf 981902375571374166)) (node (node (lf 14027202705) (lf 936849888300892216) (lf 14027202705) (lf 14027202705)) (lf 121509793800333) (lf 8523800631) (lf 8321974324)) (node (lf 10805772432) (lf 8120901719) (lf 3408159) (lf 126451891093562)) (node (lf 61026184060967) (lf 9076870068535266394278) (lf 3252619) (lf 124805308383252))) (node (node (node (lf 1646727) (lf 1153035863346249742) (lf 1646727) (lf 1646727)) (lf 1026932878448541828) (lf 141303419314385) (lf 131950456045680)) (node (node (lf 5838659603) (lf 8560081975002093977638) (lf 5838659603) (lf 5838659603)) (lf 1071978771065159878) (lf 1040507) (lf 131949449314356)) (node (lf 88858040197222780681601030) (lf 121510733439179) (lf 3391803) (lf 1035940072535146572)) (node (lf 11216124826914795094032) (lf 1080992019110461608) (lf 3359103) (lf 124807858618438))) (node (node (node (lf 11476787339) (lf 999887088273571862) (lf 11476787339) (lf 11476787339)) (lf 5973286981) (lf 811059) (lf 819750797746552878)) (node (node (lf 10268893333) (lf 1153049059767681072) (lf 10268893333) (lf 10268893333)) (lf 1728595) (lf 141304358756543) (lf 8412679167994082541622)) (node (lf 3825541157) (lf 69825364451415) (lf 3375445) (lf 1144031961553010774)) (node (lf 105015777091751) (lf 1941731) (lf 95666438078510) (lf 140752723574840)))) (node (node (node (node (lf 1204363) (lf 127558584336488) (lf 1204363) (lf 1204363)) (lf 101717040758936) (lf 1974509) (lf 1080963975187660854)) (node (node (lf 5435957263) (lf 999887088542007322) (lf 5435957263) (lf 5435957263)) (lf 1663171) (lf 1024117) (lf 1144009971320455214)) (node (node (lf 10805747853) (lf 8191327260602071187536) (lf 10805747853) (lf 10805747853)) (lf 122610110881991) (lf 3326217) (lf 112158239719482)) (node (lf 1400971) (lf 57731139018789) (lf 3457383) (lf 131949717815408))) (node (node (node (lf 122887) (lf 792721504877281294) (lf 122887) (lf 122887)) (lf 21475295280) (lf 1958119) (lf 117656804884566)) (node (node (lf 10134659219) (lf 140750643003460) (lf 10134659219) (lf 10134659219)) (lf 8707854107422429315212) (lf 17114783959) (lf 112158508154932)) (node (lf 11476983971) (lf 14564376776) (lf 3227941) (lf 1144046255204073530)) (node (lf 105015240155303) (lf 62129454243941) (lf 3449251) (lf 124805308399638))) (node (node (node (lf 1646725) (lf 1153049057485979662) (lf 1646725) (lf 1646725)) (lf 12027664485213765386246) (lf 9445818464107210014928) (lf 9060712568)) (node (node (lf 118209782145171) (lf 1153029267886997542) (lf 118209782145171) (lf 118209782145171)) (lf 1071978771065127054) (lf 2056411) (lf 139646433460276)) (node (lf 100617059360931) (lf 9224371956933029609626) (lf 3522875) (lf 1144026463994871884)) (node (lf 3691421747) (lf 1080992018976014504) (lf 3473791) (lf 15235514528))) (node (node (node (lf 7453250302387237781643) (lf 1153012774138593302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7047159881) (lf 2056437) (lf 981880382318657582)) (node (node (lf 12416393365) (lf 140752253812792) (lf 12416393365) (lf 12416393365)) (lf 14698602707) (lf 9408965512754617893054) (lf 8855419040162426601526)) (node (lf 7046897705) (lf 14967070935) (lf 3359063) (lf 9372026973210245202010)) (node (lf 105015642742935) (lf 1958115) (lf 1144009971924451374) (lf 1022431477776384068))))) (node (node (node (node (node (lf 548869) (lf 140752723673156) (lf 548869) (lf 548869)) (lf 1515577) (lf 2056363) (lf 126452763508788)) (node (node (lf 13758505101) (lf 1153030366324899862) (lf 13758505101) (lf 13758505101)) (lf 14027399365) (lf 2023603) (lf 8043744282121173909550)) (node (node (lf 1269787) (lf 140751448555600) (lf 1269787) (lf 1269787)) (lf 5973368853) (lf 2105584) (lf 1026920778920919094)) (node (lf 11879653541) (lf 6376071249) (lf 3490139) (lf 9371981942711529554020))) (node (node (node (lf 1597603) (lf 1153003977374351372) (lf 1597603) (lf 1597603)) (lf 1414197357163397146) (lf 7584211047) (lf 9060679738)) (node (node (lf 10805715087) (lf 140748495519780) (lf 10805715087) (lf 10805715087)) (lf 1679437) (lf 2023543) (lf 1035927976698888244)) (node (node (lf 1810573) (lf 1153049062452035672) (lf 1810573) (lf 1810573)) (lf 8191327264458147414166) (lf 3178773) (lf 117655797940282)) (node (lf 11879620749) (lf 9003074085041039229124) (lf 3441009) (lf 124805308317708))) (node (node (node (lf 1237127) (lf 140748226936846) (lf 1237127) (lf 1237127)) (lf 8338874188302428700867) (lf 1974385) (lf 1144034161180262490)) (node (node (lf 12013756563) (lf 140751985180760) (lf 12013756563) (lf 12013756563)) (lf 16040845521) (lf 66528440295481) (lf 1144031961552699444)) (node (lf 15369281699) (lf 14564262040) (lf 3309863) (lf 963882478765523020)) (node (lf 105015105904783) (lf 66528037642341) (lf 3375485) (lf 1022424877887946778))) (node (node (node (lf 1646745) (lf 1153040261795479572) (lf 1646745) (lf 1646745)) (lf 8486466154191170060422) (lf 9445818463007429755056) (lf 1080959575597154350)) (node (node (lf 1253401) (lf 1153049059096592422) (lf 1253401) (lf 1253401)) (lf 5436448785) (lf 1711436586065756268) (lf 100063611666486)) (node (lf 8486322024707362447494) (lf 1826911) (lf 3522881) (lf 8855473100950141190230)) (node (lf 31339638579221) (lf 909411) (lf 95666437570606) (lf 124809335046180)))) (node (node (node (node (lf 548883) (lf 1044959922079203408) (lf 548883) (lf 548883)) (lf 8120639541) (lf 8389533805) (lf 9060679732)) (node (node (lf 3154239499) (lf 1153040261929697302) (lf 3154239499) (lf 3154239499)) (lf 15638077641) (lf 1859763) (lf 963865986091106350)) (node (node (lf 119857170497674) (lf 1153030369411907652) (lf 119857170497674) (lf 119857170497674)) (lf 1531287650483863572) (lf 3547567) (lf 1080963974449463350)) (node (lf 15637815465) (lf 23623041104) (lf 3408225) (lf 1144039658134405220))) (node (node (node (lf 303109) (lf 1153040261258608652) (lf 303109) (lf 303109)) (lf 12819284142) (lf 7449927727) (lf 112159246745676)) (node (node (lf 14026940557) (lf 999895885037682736) (lf 14026940557) (lf 14026940557)) (lf 121510062301381) (lf 8121147447) (lf 1144014369366392884)) (node (lf 6375530511) (lf 9076798001593970114710) (lf 3162391) (lf 119854821228602)) (node (lf 1433647) (lf 108203214782563847118798886) (lf 3391859) (lf 1022424877082640398))) (node (node (node (lf 1187975) (lf 1153029266276384782) (lf 1187975) (lf 1187975)) (lf 125907840311491) (lf 13577312605488510795824) (lf 126452897906790)) (node (node (lf 10182836929063844724740) (lf 140753058922600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 14966939791) (lf 13872496543863466164280) (lf 125352379449396)) (node (lf 56628003282983) (lf 12765696388194831515674) (lf 3178809) (lf 8855464088253328293964)) (node (lf 7583703087) (lf 132506789404841) (lf 3473789) (lf 124806919094328))) (node (node (node (lf 1812045835) (lf 828750302433181718) (lf 1812045835) (lf 1812045835)) (lf 5973286983) (lf 974947) (lf 8412535048407959912494)) (node (node (lf 3825410069) (lf 1153029268558086192) (lf 3825410069) (lf 3825410069)) (lf 16174948553) (lf 1720444884832141406) (lf 8855355989767643299894)) (node (lf 3288670247) (lf 8523604055) (lf 3342663) (lf 9372026971011221946454)) (node (lf 31339772698647) (lf 614443) (lf 1026916381478387758) (lf 1022424879364341808)))) (node (node (node (node (lf 1138823) (lf 124809335472216) (lf 1138823) (lf 1138823)) (lf 101717040758936) (lf 8389501005) (lf 981884780365135877)) (node (node (lf 1187857) (lf 1153049058022850582) (lf 1187857) (lf 1187857)) (lf 1679563) (lf 991349) (lf 1080959576134516782)) (node (node (lf 1269909) (lf 1153040265150922822) (lf 1269909) (lf 1269909)) (lf 103367511432038939215151174) (lf 3227913) (lf 1144014369366966326)) (node (lf 3959808043) (lf 1892579) (lf 3391845) (lf 126452159676518))) (node (node (node (lf 1351813) (lf 1153003977508569102) (lf 1351813) (lf 1351813)) (lf 21475295280) (lf 1974511) (lf 1035945571099918422)) (node (node (lf 1204243) (lf 140749837697080) (lf 1204243) (lf 1204243)) (lf 8707854109071898132676) (lf 7986798679) (lf 963882476215304244)) (node (lf 2617548835) (lf 8120901719) (lf 3522847) (lf 126452159529018)) (node (lf 25841409253391) (lf 8781695141208057757862) (lf 3375481) (lf 1022424877485293588))) (node (node (node (lf 1187973) (lf 1153040261392826382) (lf 1187973) (lf 1187973)) (lf 1630279) (lf 141303419314353) (lf 1144046255673950320)) (node (node (lf 5838921751) (lf 1153018272770555942) (lf 5838921751) (lf 5838921751)) (lf 999913480043151502) (lf 1007707) (lf 131949717749812)) (node (lf 88859811120682653817520134) (lf 121510733373595) (lf 3440955) (lf 1080976068808933452)) (node (lf 16174686383) (lf 8855486620552901755048) (lf 3383707) (lf 124808529707088))) (node (node (node (lf 13624270987) (lf 140748227002390) (lf 13624270987) (lf 13624270987)) (lf 7047028805) (lf 679987) (lf 819750798014988334)) (node (node (lf 10805780631) (lf 1153035866164822072) (lf 10805780631) (lf 10805780631)) (lf 712787) (lf 9445881521099734106334) (lf 8855401025763917086774)) (node (lf 7046766629) (lf 6376087639) (lf 3424597) (lf 8855464095949909688410)) (node (lf 105015777091735) (lf 2056429) (lf 95666438111278) (lf 124807724646468)))) (node (node (node (node (lf 1335435) (lf 140753059471464) (lf 1335435) (lf 1335435)) (lf 101717040758936) (lf 15906676941) (lf 112159246352442)) (node (node (lf 3288473613) (lf 140748227035162) (lf 3288473613) (lf 3288473613)) (lf 1794251) (lf 8389566517) (lf 100059450884148)) (node (node (lf 1319061) (lf 1153040265822011472) (lf 1319061) (lf 1319061)) (lf 119311441649815) (lf 3195149) (lf 112158508154938)) (node (lf 11745452195) (lf 107598678076773038304280644) (lf 3359083) (lf 1144046255204139120))) (node (node (node (lf 188423) (lf 828750301896310798) (lf 188423) (lf 188423)) (lf 4765294659) (lf 16040911023) (lf 1144031962157006934)) (node (node (lf 10403094675) (lf 140750777221190) (lf 10403094675) (lf 10403094675)) (lf 14966989003) (lf 17114783927) (lf 1144026463994478644)) (node (lf 8338730055520019054755) (lf 119311374549144) (lf 3260709) (lf 8322482234)) (node (lf 97318524477583) (lf 66527500755045) (lf 3506553) (lf 1022424877619511318))) (node (node (node (lf 1253521) (lf 720658413683654676) (lf 1253521) (lf 1253521)) (lf 14430052551) (lf 9445818464107210014896) (lf 139647037456504)) (node (node (lf 819738705199775878) (lf 990906278371524646) (lf 819738705199775878) (lf 819738705199775878)) (lf 1071978770662473870) (lf 1711436586065756268) (lf 963870381587251254)) (node (lf 127005875298467) (lf 9224362949183415074970) (lf 3350935) (lf 8855419057754612645974)) (node (lf 3959857203) (lf 909421) (lf 3506559) (lf 127558583844968))) (node (node (node (lf 1206973497100812292) (lf 8560081966206000955414) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 13490512069) (lf 2007267) (lf 95665565155374)) (node (node (lf 14563877013) (lf 1153043562746331192) (lf 14563877013) (lf 14563877013)) (lf 14430134467) (lf 17249059056) (lf 981884782378696758)) (node (lf 11342766245) (lf 140202699612375) (lf 3408215) (lf 119855089909850)) (node (lf 135801968320663) (lf 1958091) (lf 8925954100) (lf 1022435875822960708))))) (node (node (node (node (node (lf 155655) (lf 124809335324742) (lf 155655) (lf 155655)) (lf 3825655861) (lf 1663147) (lf 131950321729588)) (node (node (lf 1679501) (lf 990906277297782806) (lf 1679501) (lf 1679501)) (lf 14564270277) (lf 2056419) (lf 8486466139891008454702)) (node (node (lf 6107389979) (lf 140751985426520) (lf 6107389979) (lf 6107389979)) (lf 5973254165) (lf 3162371) (lf 9371972910223507357750)) (node (lf 12416524453) (lf 193520355442768) (lf 3539291) (lf 9372026978707803340900))) (node (node (node (lf 7158066364012550996100) (lf 828750301762093068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104749883086422042) (lf 8523751535) (lf 8926494778)) (node (node (lf 11879456911) (lf 140748629737510) (lf 11879456911) (lf 11879456911)) (lf 44535388921869) (lf 8523817079) (lf 1080963973643681844)) (node (node (lf 1812127759) (lf 140752388325470) (lf 1812127759) (lf 1812127759)) (lf 9076798002144061571222) (lf 3195157) (lf 117656066375738)) (node (lf 15906250893) (lf 8707908163813707907236) (lf 3457393) (lf 1022424876948422668))) (node (node (node (lf 1368199) (lf 1153011674090078222) (lf 1368199) (lf 1368199)) (lf 1613893) (lf 62129454063665) (lf 1144039658604183652)) (node (node (lf 14161240211) (lf 122060555944030) (lf 14161240211) (lf 14161240211)) (lf 14966988943) (lf 66528440164409) (lf 119854821228596)) (node (lf 15369314469) (lf 12765696389844703002698) (lf 3309873) (lf 981896877006602316)) (node (lf 8781442908838841073806) (lf 66527500738633) (lf 3391869) (lf 124805576917028))) (node (node (node (lf 1646761) (lf 720660612841160726) (lf 1646761) (lf 1646761)) (lf 1646665) (lf 974965) (lf 95665565106222)) (node (node (lf 1677910037) (lf 8560118009296671146032) (lf 1677910037) (lf 1677910037)) (lf 7583965201) (lf 2089087) (lf 100063880101942)) (node (lf 8486322024707295297670) (lf 6376087639) (lf 3547567) (lf 1035945570093285462)) (node (lf 31339638464533) (lf 909387) (lf 95666571788334) (lf 140752723410980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 140752723771472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8120639529) (lf 7584194637) (lf 8926494772)) (node (node (lf 9961448974183116652550) (lf 999920073622405142) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15638143177) (lf 1728691) (lf 981880384600621102)) (node (node (lf 10805797005) (lf 1153049061109858372) (lf 10805797005) (lf 10805797005)) (lf 1761367) (lf 3383707) (lf 9372026953419035902006)) (node (lf 15637881001) (lf 827491) (lf 3440993) (lf 1080990362460094566))) (node (node (node (lf 565253) (lf 1153002877996924942) (lf 565253) (lf 565253)) (lf 17047216310) (lf 8523735087) (lf 1144026464464650316)) (node (node (lf 11879587985) (lf 140749300826160) (lf 11879587985) (lf 11879587985)) (lf 121510062301325) (lf 8523800679) (lf 112155286782004)) (node (lf 157236471218198) (lf 1777753) (lf 3211543) (lf 119855089664058)) (node (lf 26941189349415) (lf 135805189808295) (lf 3424627) (lf 140752723230734))) (node (node (node (lf 1253511) (lf 1153030365788028942) (lf 1253511) (lf 1253511)) (lf 918844288368394372) (lf 132507192074449) (lf 1144040758250029158)) (node (node (lf 83572884127876) (lf 1153018272636338212) (lf 83572884127876) (lf 83572884127876)) (lf 16040845511) (lf 13872496543863466033208) (lf 126451891093556)) (node (lf 56628003266595) (lf 104576584825607806998102042) (lf 3277113) (lf 1026932873280389196)) (node (lf 7583703081) (lf 132506789388489) (lf 3506557) (lf 15235268768))) (node (node (node (lf 9597722763) (lf 104464343285782) (lf 9597722763) (lf 9597722763)) (lf 7047028807) (lf 974931) (lf 8486322024702932336686)) (node (node (lf 5972893717) (lf 1153040263674527792) (lf 5972893717) (lf 5972893717)) (lf 16174948497) (lf 1720444884832075870) (lf 918834387595395126)) (node (lf 3825541159) (lf 778327) (lf 3211601) (lf 117656066654294)) (node (lf 11437512781245968695318) (lf 109412288176133264657432618) (lf 1080959577006932014) (lf 124809335144496)))) (node (node (node (node (lf 1204359) (lf 140752723837016) (lf 1204359) (lf 1204359)) (lf 12416630952) (lf 16175177957) (lf 981884780365135879)) (node (node (lf 1140973581) (lf 104464343318554) (lf 1140973581) (lf 1140973581)) (lf 14698520779) (lf 8121131061) (lf 95665834098734)) (node (node (lf 1269901) (lf 1153043563685855302) (lf 1269901) (lf 1269901)) (lf 103367511432038939215151126) (lf 3260681) (lf 963882476215304250)) (node (lf 1433771) (lf 1859779) (lf 3457381) (lf 1144040757646000230))) (node (node (node (lf 1613957) (lf 720660612304289806) (lf 1613957) (lf 1613957)) (lf 2621496) (lf 16175194287) (lf 1080981567373705302)) (node (node (lf 1543675923) (lf 14765506720) (lf 1543675923) (lf 1543675923)) (lf 8707800064226900869260) (lf 7986667575) (lf 981896874993221684)) (node (lf 11208532131) (lf 991321) (lf 3178789) (lf 131949449314362)) (node (lf 105015240155307) (lf 9076870067985174806694) (lf 3408249) (lf 124809334915092))) (node (node (node (lf 1253509) (lf 999920073085534222) (lf 1253509) (lf 1253509)) (lf 56630687899719) (lf 132506789224625) (lf 1144046255808168048)) (node (node (lf 84023517546404981246148614) (lf 1153022670817132582) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1071971074081079438) (lf 1007675) (lf 8322482228)) (node (lf 88859811120685952419553286) (lf 9224371956933029675210) (lf 3473723) (lf 112158508515404)) (node (lf 16174686353) (lf 1049465172316979368) (lf 3408255) (lf 118757994029144))) (node (node (node (lf 11476885643) (lf 6494001593950499291158) (lf 11476885643) (lf 11476885643)) (lf 5973352521) (lf 111830139851395718072385586) (lf 918829986595946542)) (node (node (lf 12416393367) (lf 1153040264211398712) (lf 12416393367) (lf 12416393367)) (lf 745555) (lf 9445881521099734106302) (lf 963870383869182006)) (node (lf 3825606697) (lf 8523604059) (lf 3473749) (lf 1080983765390327898)) (node (lf 101717107859607) (lf 1941707) (lf 95666572329006) (lf 17181728958)))) (node (node (node (node (lf 1597579) (lf 140754334580840) (lf 1597579) (lf 1597579)) (lf 12416516248) (lf 1941733) (lf 125353251864634)) (node (node (lf 5435957261) (lf 999920073890840602) (lf 5435957261) (lf 5435957261)) (lf 1663115) (lf 958565) (lf 918834384642424884)) (node (node (lf 14832378005) (lf 140752254009424) (lf 14832378005) (lf 14832378005)) (lf 118211661586583) (lf 3244301) (lf 981902372551442490)) (node (lf 11879669925) (lf 134705812644037) (lf 3285391) (lf 1144046255204171888))) (node (node (node (lf 319495) (lf 104464343220238) (lf 319495) (lf 319495)) (lf 13356277955) (lf 2089199) (lf 1035947770123173978)) (node (node (lf 10403111059) (lf 120960239009872) (lf 10403111059) (lf 10403111059)) (lf 14027415695) (lf 16577781975) (lf 981902372551442484)) (node (lf 10773132748219717271556) (lf 14564376728) (lf 3162407) (lf 139646433427514)) (node (lf 105015240155279) (lf 66528037642343) (lf 3539321) (lf 140752723296278))) (node (node (node (lf 1384593) (lf 792721505279934484) (lf 1384593) (lf 1384593)) (lf 14430036163) (lf 8892402629997261095088) (lf 139646903238780)) (node (node (lf 963853893275631750) (lf 1153035864956862502) (lf 963853893275631750) (lf 963853893275631750)) (lf 1712209) (lf 1711436586065756268) (lf 981884780365168694)) (node (lf 127005875364007) (lf 9224371956382669815962) (lf 3375425) (lf 981902374564741206)) (node (lf 3959873587) (lf 893027) (lf 3539327) (lf 17181728928))) (node (node (node (lf 9887797105876965343236) (lf 1153018271696814102) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 14027399367) (lf 2007251) (lf 95665833590830)) (node (node (lf 12416458905) (lf 1153049060304551992) (lf 12416458905) (lf 12416458905)) (lf 14430134419) (lf 2105598) (lf 981884782647132214)) (node (lf 11879653543) (lf 17114587355) (lf 3424599) (lf 1144034160576233562)) (node (lf 9076653869361651925158) (lf 1958059) (lf 117656670355508) (lf 124809335308356))))) (node (node (node (node (node (lf 286731) (lf 140752723689542) (lf 286731) (lf 286731)) (lf 66524279136309) (lf 9224444023323630321834) (lf 8926462004)) (node (node (lf 1171471) (lf 1153035863883120662) (lf 1171471) (lf 1171471)) (lf 15638012101) (lf 2056403) (lf 8855401021365870575662)) (node (node (lf 14698111123) (lf 17181671614) (lf 14698111123) (lf 14698111123)) (lf 1531287650886631492) (lf 3416479) (lf 8855473083357955145782)) (node (lf 15637749925) (lf 23623090264) (lf 3318163) (lf 125352648048740))) (node (node (node (lf 106501) (lf 140748226920460) (lf 106501) (lf 106501)) (lf 11585104749883086422042) (lf 7584210991) (lf 1080976069815566412)) (node (node (lf 14026940559) (lf 828759099197292592) (lf 14026940559) (lf 14026940559)) (lf 44535388872717) (lf 8121147495) (lf 100063611633716)) (node (node (lf 6375563287) (lf 1153049062854688862) (lf 6375563287) (lf 6375563287)) (lf 9076770979996205891734) (lf 3227925) (lf 1144031961552699450)) (node (lf 1351821) (lf 57731273252903) (lf 3482023) (lf 124809334849548))) (node (node (node (lf 1630343) (lf 1153012773601722382) (lf 1630343) (lf 1630343)) (lf 6778626117) (lf 13577312605488510992464) (lf 1144039658738401380)) (node (node (lf 7748434236364146507923) (lf 17181671584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040730767) (lf 66527500640313) (lf 119855089664052)) (node (lf 1026913085091496068) (lf 12765696389844703002650) (lf 3424565) (lf 981896877275037772)) (node (lf 8781505959783715651726) (lf 132506789404901) (lf 3416479) (lf 124805711134758))) (node (node (node (lf 7379454317793767374980) (lf 990876590483390486) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 4899528773) (lf 958547) (lf 95665833541678)) (node (node (lf 3825410071) (lf 1153022671488221232) (lf 3825410071) (lf 3825410071)) (lf 12396716465226405969936) (lf 14093884496544902529118) (lf 8043699250522946633782)) (node (lf 1384489) (lf 8523604059) (lf 3162439) (lf 1080981566367072342)) (node (lf 11363716797751741530132) (lf 909355) (lf 918829990555516974) (lf 1022424878693253158)))) (node (node (node (node (lf 1138821) (lf 140754334384208) (lf 1138821) (lf 1138821)) (lf 8120639513) (lf 8389501029) (lf 139646903238708)) (node (node (lf 11745239183) (lf 140752253534230) (lf 11745239183) (lf 11745239183)) (lf 1663051) (lf 9224480056518695862450) (lf 9371927869829187059758)) (node (node (lf 1319067) (lf 990906280519008326) (lf 1319067) (lf 1319067)) (lf 52232775721031) (lf 3178761) (lf 100063880609846)) (node (lf 8560118009301034123428) (lf 843875) (lf 3490145) (lf 1080990362728530022))) (node (node (node (lf 1155205) (lf 720658413281001486) (lf 1155205) (lf 1155205)) (lf 17047216302) (lf 16175194343) (lf 1144026464598868044)) (node (node (lf 14027071633) (lf 882806692772347960) (lf 14027071633) (lf 14027071633)) (lf 130306155323533) (lf 8523800663) (lf 8053538868)) (node (lf 157236471185422) (lf 729175) (lf 3277079) (lf 1144034160575987770)) (node (lf 26941189316623) (lf 9076870068535266394310) (lf 3539315) (lf 140754333843470))) (node (node (node (lf 1384583) (lf 990906276760911886) (lf 1384583) (lf 1384583)) (lf 1026930679425286276) (lf 132507057856721) (lf 131950321827952)) (node (node (lf 5838675991) (lf 1153040262869221412) (lf 5838675991) (lf 5838675991)) (lf 14966907023) (lf 1024123) (lf 126452159529012)) (node (lf 56628540203047) (lf 122610379350171) (lf 3359035) (lf 8855473095452583051340)) (node (lf 7583703057) (lf 1080992019110461640) (lf 3539325) (lf 124807724400708))) (node (node (node (lf 10403045515) (lf 120957017702422) (lf 10403045515) (lf 10403045515)) (lf 5436416069) (lf 974899) (lf 8855256906177794457646)) (node (node (lf 5973155865) (lf 140752253747248) (lf 5973155865) (lf 5973155865)) (lf 1080978823225868432) (lf 14093884496544902529118) (lf 8043744286519220420662)) (node (lf 7046766631) (lf 1040479) (lf 3244369) (lf 1144031961552978006)) (node (lf 11437512780695877238806) (lf 1958125) (lf 1080959577141149742) (lf 1022424879901212728)))) (node (node (node (node (lf 1335431) (lf 140754334449752) (lf 1335431) (lf 1335431)) (lf 12416630936) (lf 16175177933) (lf 1080963975053443126)) (node (node (lf 3288473615) (lf 120957017735194) (lf 3288473615) (lf 3288473615)) (lf 13758980235) (lf 8389566565) (lf 1144009971320422446)) (node (node (lf 1810587) (lf 1153049061244076102) (lf 1810587) (lf 1810587)) (lf 103367511405016791359471638) (lf 3293449) (lf 1035940071326974010)) (node (lf 1400995) (lf 1859747) (lf 3359079) (lf 1144040757646032998))) (node (node (node (lf 1105927) (lf 990876589946519566) (lf 1105927) (lf 1105927)) (lf 2621488) (lf 17114718439) (lf 117656804851798)) (node (node (lf 1812111379) (lf 17181425824) (lf 1812111379) (lf 1812111379)) (lf 8707854109071898132620) (lf 17114783975) (lf 112158239719476)) (node (lf 11476967587) (lf 729113) (lf 3195173) (lf 131949717749818)) (node (lf 97318524510351) (lf 1908841) (lf 3424633) (lf 140752723279892))) (node (node (node (lf 1384581) (lf 140752253468686) (lf 1384581) (lf 1384581)) (lf 56630687883331) (lf 141303419117745) (lf 8926494840)) (node (node (lf 118209782161559) (lf 140750240399398) (lf 118209782161559) (lf 118209782161559)) (lf 1071978771065159822) (lf 2089211) (lf 139646433427508)) (node (lf 127005875314855) (lf 9224371956933029675162) (lf 3506491) (lf 1144026463994839116)) (node (lf 1080961229026295952) (lf 1080992019110232232) (lf 3441023) (lf 124809066578008))) (node (node (node (lf 13624369291) (lf 8560036930209727168534) (lf 13624369291) (lf 13624369291)) (lf 7047094345) (lf 2023669) (lf 963865983540740142)) (node (node (lf 14563877015) (lf 999920075904106552) (lf 14563877015) (lf 14563877015)) (lf 6107619411) (lf 9445881521099197104318) (lf 8412697182392592056374)) (node (lf 7046832169) (lf 8523604055) (lf 3490133) (lf 1080983765658763354)) (node (lf 100617327796375) (lf 1941675) (lf 1144009971790233646) (lf 1022425980218163268)))) (node (node (node (node (lf 1335443) (lf 1152999579327774732) (lf 1335443) (lf 1335443)) (lf 1414197357163462698) (lf 1941709) (lf 131950321729594)) (node (node (lf 5436219409) (lf 140752253567002) (lf 5436219409) (lf 5436219409)) (lf 14698504387) (lf 958517) (lf 963870381587218484)) (node (node (lf 1319053) (lf 140752254074968) (lf 1319053) (lf 1319053)) (lf 135804116066455) (lf 3260685) (lf 1035945568885194810)) (node (lf 11879669901) (lf 128108474179749) (lf 3375473) (lf 139646433460344))) (node (node (node (lf 581639) (lf 120957017636878) (lf 581639) (lf 581639)) (lf 14161584323) (lf 17114718383) (lf 1080983766396960858)) (node (node (lf 12013723795) (lf 140751448309840) (lf 12013723795) (lf 12013723795)) (lf 14966988999) (lf 16577781943) (lf 117655797940276)) (node (lf 10773348921001831055364) (lf 119311374549144) (lf 3211559) (lf 139646433460282)) (node (lf 131403519221903) (lf 62129454243881) (lf 3187075) (lf 140754333909014))) (node (node (node (lf 1646737) (lf 828750302298963988) (lf 1646737) (lf 1646737)) (lf 15503777987) (lf 9445818464107209818288) (lf 139647037456508)) (node (node (lf 963870386017198214) (lf 1153040263003439142) (lf 963870386017198214) (lf 963870386017198214)) (lf 5436448841) (lf 208915598884980) (lf 1026920777309962294)) (node (lf 8486285992611741450374) (lf 14832853197) (lf 3408193) (lf 981902374833176662)) (node (lf 12282388643) (lf 893003) (lf 139647037456389) (lf 17181925536))) (node (node (node (lf 1207006482650996740) (lf 1153022669743390742) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 14564270279) (lf 2023651) (lf 1144009971319914542)) (node (node (lf 14563942553) (lf 140750777466950) (lf 14563942553) (lf 14563942553)) (lf 14698569923) (lf 17249059056) (lf 8855464076158700388406)) (node (lf 12416524455) (lf 17114587351) (lf 3359067) (lf 1144034160576266330)) (node (lf 9076653869361651925142) (lf 1859787) (lf 119855693643828) (lf 1022439174357893188))))))
set_option maxRecDepth 524288 in
private def p15044 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x203e407887d10f5203e468887d11fa07ac449466d82c6237433689b701fe22b2336c05b110e234446983bd088a19b4407880d035e2144039c09100e201cc20348d391a603fc46548d38396234a46ec16311ba239619f89b691bb221c46e83bd039619b246ec1cb0682234e33483331245221e4ed887d01be03dc4db844511e6131c48d487d910e234c47381eb10f9221e468844511e607ac44348d191c6111446e487b91a223940f5887a93bf053c069887890eb034c0a7887490ef053c43b49dd877a276e10488fc936f23c447684c711cd090613183950482123a03cc48f018e01e2486c2fb05fa009203cc40107fe01e44c744ef885612b427741d583aa26da46cc8d91219276621989d785260b5a4eac04f002e051a4e9c43305d2117a4dbc43305da117a2e2c9b70b89153e267854e93a3125c20784dd899e13724bcc1931261137e26784de928f064c4a3454f89ba25e42a7490b8b9e142c11948d991b20e9c48549cf805e00cc0e981950351270e4e18048939b01244e1807e939710bc1d849a792be15722cac5a70b29144e2d885130091170602489a7027906e60dc815e8a5716fc29545ab8b8e16ac23a45258b8214924e1c51b0a2115262dc85488b5b16e42d684748aab27242aa456d8ada146e2e0851a934f14dc28845398b6214e24c5c6450c8e019a4c2c0a700cd25f60808066838f074c21a81c689c724cc24c84e292bb0a6c4be46d193660d6c203830105fe0664366c197004915662ac85650b091b2e26a892c8aff25742bf41ef896a07ba1b8c3710d5d13b6056813089d316e42be437186e21b52251c37513190fce2b2855886e30dc41b1841f0d6e13541f986d70d96170c2e9857f06fa1b14148810506910fce20c86d1084a0dc41b184d5139613b21b8c4d507e61b5c36585c30ba6174436683710d8a128c23789c2894710644c586d086e310643688425131a0dc435f84a309d11b3620c86d107e61b5c20f86b70d96170c2e985d10afe109426a82f10d9a1b14148834506e2273425186be8d9b135417c89a70d7d128e25686cd09460fc41f78261139e26141da49cf883210741fa83f107de098416883af05160f624e6c4190da20fcc36b842509aa13a44e5c5d10ba6170c36549c98b4e16624e2c32f1241153e2e8854f137f1344274846f043d269e25784e887e726fc36284d508120fcc1f789c50d4e0f441148665032627242a785d3134d272626a840907ea0fcc111821f020611a41ae84dd05f2171435f85c706da0cbc4e3c58b070d271626a81dd13860bc417c86bf096a12641ee49c389aa0fd41f9835d02061b2c11089c192be170a4dfc6af0daa1b2c4c1c5c30ba6153c2bf85a8926313544c145a989aa0414498822107d616a2365c4d50812136c24b841d0d9526f617b8365068926ee26a810506d20d224dcc589071126de2e3858a885312b421484e6936b05740e249b387fe12241ad49b18536101a4d3c5c3134d07be06981ee935f0ba416a45158a2a012218ac2f7062926b620b84589357109427349a988320a6c4cf489181a622424d3c49909b9269625c84f28a0f141c2e249a38ba615fa4c8c4d306920d1c1f2899093430b841c4496384c224a22c7c5c50b8e157a2c0c99d080d143626785d10baa143428385c30b02258a284c5090b1d038605e80e0867b0cbc18a43398672018c19e43298afe14342cf844a86470ca42408322933f10cc203499d853a0a64012499b89a2136c4c3899989a212b421484e8932f0e4c21c8261097a0ed227ac22909e9166e1c9839702bd0fb6286859b07d926561f685c30ba6166a2c1c5090b05264e2e38580932311b4273498f872a0e5c012498d89a213b22d0c5c50b8e16824c5c42513131344274498792f217424c2c4ad09621b340ab86a69307077410f422783260774113498181ee036a4bfc2f3062525f617c835489cf1344273497b8afe25e62e985c292ef02e406645158b3a14520bdc1e1091e03040ff4135806605ec09a8146842707cc1094929897e24a24bac4390526101a4b9c22b087e08b24b8c295080d25be023828100cd25b64658445117d22ae45584f1115914de2e0853692d305ec4b4496b81fa04c24b4c045026a05824b3c04502fa058a4b2c04904b2143c2b3c5bf0acd155e267854f0aae143428485c30b06258e1a3834908ce138e1ef84e28b5311cc1a543dd87ba138c2e1850d0a9e16a410f83e908e90f761ee83e108ea087c2d685b90aa5258622082da92bf174c2a7495d8ba61622495c92b06b9256e102823492b30cbc1c243a387220e8a49fc4d9052a0d6a2b1c93f0f19142e285856292af04141134955925e16224a9c0d30259254626c82f906f20a6c1aa494f89b20be41bc829b06b92526268894e8aa313444a4850d0b86250c2a885070baa253e27584ed08ca0f6c26e4943844211a44a1494d8baa252e2e38550929313442a785d1044211bc275494783b6087a4a2c20b0469250e11183e109b92506268857f0b02143428385c30baa136c1ed84e6927f1e441b7893d894a1344275893b8ba214342c48939866a0e1a10bc3350999085610b8061042924de248841309b924d619984a9092a082c266493389a60bd41a2493189a60414111492f8ba61742496c4b109d524ae17f8301004924a61c9843b02ba0ed21e8c4bb09f10f3e1e7806507a1) (q (ReplayFast.packedGroup 6 0x15ec0b1831304a61b42431c9930a0e138a343c81d0112018438483d710c6249c34388cf81fe2322407c81d127610a2044c81d0112203a43ac2910b21022604488630de61c241a0833310f6221c1be870d0e16207438384290baa141c248887510a21baa443c3410de61c2438588178df20ccc40a8817088220742df86eb0526106c43fc195080d21ee38487070dfe0f3c1dd892290ef076c11248758de60cec197835f123d218e40e870706fe0de438686f908521b86385850d020a1b82428c41309b90226044881d86c60dbc1b6870d0f7e1bca0a2c491028916fe24885978826165c166c97b09b902260448707059a1d8c3df85be901f1c241a1833512411efe21e84f68ec71c24379834106662482166c2dd0cde0b1438587630e1a13bc2ea850713260b323b1c70906fe0df406f86f306821be419982f710a6222c1c281250b16264c1a345d98a120e122cbc2f7033b0a441a2408981120674282c4b906fe186223cc18b07a50b3638484910686051419a891f0dd6138c1af86f88593124c118c335099106763848343066a08c448241458826266a044c14501121c2a0a2c36d0de502260a287630e12124406f87070cde10ac04482cd07761bfc20e87070e120eec37f876312ce11e428287630e121bcc21e83410666244c16485d3033914163848253074e235426383410da111e64b387070c32238423b83a70746174c48a42cd8e121bcc44982cd0e0e1bcc259859707510b3618883411245022624889670e0e1bcc06f866f08561c3427785d90bae14144e4856b0b7e1efc1dd83a70dfe022416682c90ba610740cec39107460e9423c819d080d1efe25983a909920c44449476383160f5a30cc43d092d022611888fe801b022400642d387f60b4a0a2c61902891b4646f83a712251a1e47d84c71241174e11e82628b8f091c1cd400d801a143a2dfc231121116e614889328b6f009c4e645b189b21b422d7c4cf07b901ce020807289c7133c27145a789b224aa2d2c4cf1285167626a895689df134427744f589ae13d22c9c4d5128d06e602281b88b23134c4de421381ea084a2c3c4d11259088e26a822287370e341cd40cb8052032a1d4c38f075104fe015813e828300ac0a0413d805604f203dc02700f501f6013807c80ff009c03f40d580760352046c0390119054e01e815282a300f40a84155807a055212cc03f04b113ae26884ea8af3171c2c945698ba615e229dc59d0a75147e2ce851e8acb16742b445418b621502293c5b10a4d14ce2b285328aef16442bb45738b4e16922b5c5b90b6d151e2dc85468ab716e42b945458ab615aa2a1c5870a8914f62c38542801b16fc00645198b7e14f223ac5af08e9012628c80488a2f145c02445118a220122287c50f0091087e26a821e84431354110422589aa0892270c4cf09c1198e26789368693134c1a4434d89a60d321a2c4d306890d1e26983468697134c1a541d5883207522e8c0431301166e1c989ca8b330ba44ec457d882e274a27cc4d912b9071e0ca81c689ef135c4d244f3806225da070c04301c1057e022815e82c301140b04263808e098a26dc4d709ed125e26b84f28813135c27c43d189ae0f420b1c04502c50d6626c835886af13641ab435d89b20d721aac4d906a90d6e26c835a82770e5c09d4243872a090a1dac3930769037602180dc81bf010c06f409180820242066c0310199036e02180da87670e4c1d943b187260ec21d7c393075d051e0198146849b00d41264251806a0942127c035049d0e961c883a4875700cc4ea42078832273a0c7c4d913650596022859a828b1c2c0a281650e121bcc1a0836d066624841be86f90812133c20e841f0dfe1bac24b829109b625ec4de41658e0e1bcc0b287090776107437f41658e0e19bc267870d040e17442e985b309661c2424887bc828b1c2c0b287070de612cc3848491087a1c344cc85d10ba616cc3de87070cde1c344cc85d70b7215f437983770ec61c2438383bb0dfe0edc37984b30c2e05241d388e5035e05140338663098e25fa0a2c145031d081e1bb84ee82cb1a1c38386f3096619bc215838f0e16133c30b80df0e12081c248805d02ca0f3c1c8866d0b320eac2cbc5970ba616cc3dec331099119b638486f306820ccc47645998e121c1c37984b30cde10ac1c780df035e19b43de870d06ee13bc2e885d90ba6169c2d9859909920c441d447bd8e121bcc26b807306820ccc4294165896610ac1c7881d103623c4449807310b206bc47183ab02ca165c01185d304c616cc48b83110991141611888d6801b141400646878d0e1d8e3798709067e185c3b184c711be25a40b288cf003e033435281e510c51d8e19888f48d0f1c1c0a483b70c2e1c2410383bb031e051437f466d90661ef43df8072840f0f5c336816301be019c10386870f1a1c2434988750ecd1a1e1eb88e4840f037c0b182070f1a1c2434989df0ecd081e4078163040e19bc34388d5098e0cfc46f4687835e198c10586a48cc7212405188b2840f037c0b188510ec61a1c43f82070cc51d8e0a7876301a6082443f485184122352407c0df02c60f5c407878d0e121a4c3b380d310ed203e0b183d7101e19bc47181af10b2028c465480f87ae276a343c0d30d0d19b60b1866d10f6214440780f310fb25b4456487b8cda058c06f880f10a319c40e5822b11d1) (ReplayFast.packedGroup 6 0x125c221807f039a069445f896d0706230c0da83d6834b1efc4ed891d0fba073426b8443039e10fc4ee805b014e037c0d241cf93b610f411584da839b01fc48e81cd117e25b41c1828d11850736132806500c601fc0e781cd123a0a2413e8283055213d410d88b3118622ec45c82e501de00fc11d802d12c90aa613e828b051201fc0e5891d0f7e0aa4172c8c3061e22ea156c065136d0aa624b861900ca018c25d821b0cd101fe48e844300fe0a8c17082ad0552017c03281d711590ab648e87bf09ea0ab403180df115a27940d2c1a510850ab603f82e10546247422182a9915a22fc054c0b105dd01fe48e87bf088602a403f419f8da2248a09fc2ad05dd02a645680a9027e22fc1c188c3033e075c03281b580c20cea0cfc4f513ca210c172834101ee069209fc0a90fba135c09f8843033e13d421f84db036a0aa417782e580c6037c0d2c12b10e5067e05484d703ae067c032843d05520bba09fc4d7034a067c09f407f923a1efc24b844300fe024c17288ad104e22fc04a884313ca075c0328061031605f40c482c10682232c45288b31176278c461407f923a1efc22189e100fe210c094812b113621cc07080bd09ea03740c1c06112cd01fe48e807f104d04fe15e843d080d01fe052844313ca075c0c4817d0306062c0b3891d00fe147446588a3114a22cc29c8541026604fa4f2c43f037a136a4f0c91d1159277e07f813093b712ec30c491d93b627844ef891c93c70c3c26383a70ec92476090891c93b71efc19c48d781fe235c4ed491d923a0e0c48f49e18242249240ec35f1039275e21e89d693bf135c22180af087a186426d847f097608ac098806313bb0bbc149887f883e21fa342c063026119a6334868513ba1a224edc0ff068115764af81538aba08d209fc13f027a0ee41028152934b09b4289458f92b6163c21dc40b0763126c26e42af83d2034c4d2888a82bb12fc21d815d07610aa615482af080d276607680b5062203524eac293056d274e20f82b88187030c24745218a3614824e7c26105d20f5a046c069011926fe497895f137d0806245847f040111ae2358471139b26244a6c94d043d15160c18146809302b44b5400b8a2a0124297854501aa002c12c49cb88de087a0aac16b02a9272602e805b0439271e4868324937b01b404849b780c6086a2e9c27b0ba526ce099813c92ab25541c449a581e6037a41ec43902b60ed2292c0cb0a4a14b219ec125107907b619781ed0679260624884de92ef0cbc1c3496983b608824b3c05b03ad257625284ea83b3034c25a81d892af0cbc19a8766928f0414470456d8ada01f20f6c3870ad216220ecc20503b207b24a1c5db0b9a25222d2c1050b4924ae2c2858307e6176c4954941887212f413083ae92770fac1124937820a2422496c5d512961672495c98d09d60f9c2378224924f10b44c649158932137a27ac4bb087e13d2489c4a70b59242617a834691ff082426648fd852226ea479c4dd130e13aa208c439082123c607880da91db218c19a89c691d30fac1a441ef83ba07ba473c06500c20d0a472c0d3096a0cf6179833c862b034c18a48e383ba0882470c5570441237e07b80de91bb03fc1a188d780be04c246ac0fd0435234e02d82ee91a303cc06d40898a060222467c49910a225ec2dc488787be137240ec2950e0d205e17983068e1b12bc19784eb12aa0e1a1adc29506be0d6a184c499065e05160a284de83c7156c2b585ad0612078c26646f989260cd437c449d894a12742dc434585ea0d12208c26105a1022604484110872207424b870d0e12124c19a89210672098425e83af076e1be23b1c23f0499125e25b8437092d1c1e20f8085056d12762c185db09d50d1624c886312820d142ea849c8df3129426485b3125e13aa379c333070d1046208837906fa1bcc386870909261c2c19784af06c616561c385758b161624283892f09ba0f6c2734411811210e41b186f905ea1044386838104c212f41d783b70e12129419a8493099216d42d989930ae324bc1a2849d87ca139a208c70b06c60dfc40786f28737091c208849d05e60c1c2ba85710b2a15a41cd83130dd70edc12983ae8dc3160c1a34617930e13722bbc5770b9913e626e84b3938208820a2c5cd0a120e1a044c4b3103a1c2404488d10de5022625980890e121c1c3df84f90e1a0d7c38581450dd5058e24c885081132074259808900ca1c1c37c87090c2e10a438687bf0de6058c199828d1241185e40e86e089671c2c25987630de61c241b1808900ca018c02f861709ae10f41be86f902c616fc14583cf12de0a343758391102e106c149887b80e60b523b1c70706c6141438684290baa218c1bc86f88cdf230c45d831110e519b603780908407141c2da40898cda022440e870904061c343df86f30ec60ccc08089208cdb0d8c044866d0e1a080e38384290bae15ac25682030e121c2c24882168cdb0df404488cf06fe1bcc38483330e0e058c030818902fe0d04336892310f6237c3688887059e19bc0d78852919f06341eb480f865e218c4e3453d8a2e14f40a845c7877610442e34687932616e2044c0890d0e1bcc40788ce91a30ccc19c8920919f207419788cf1241203e343808900c20f5c0b1837d09671c34383880f0e11058e379870906660ce443d89230e161be417b83330e0e12cc40e8863102e))) (q (q (ReplayFast.packedGroup 6 0x26ce0c488d489a310cc174845c8607134418145ad83ba27b44d9459b885a262223ac4bf0b350fa608283750aa10f8e1af895083cf129426881e686070f8c23a85ad07e6175c18141e78416076c50981e707c70fa41f14a138416284a4f9c9f30b250d161ba83448c2f10d430b4a2b852a0d7c4de4a01897618661be861889ef0dec27b45ab85d22802238c94b09aa076c23885aa94530f1c22e49d5882e0ba44ea4a278ab22422512c2e905260ad2511c2e914430a4c3834239839608e2502c00b051a28121d7c437075d24de1b484970b16264c49b4a1f866a125a50ec20b143715742c94a198a162832225c1cb0895285e1bf83d0899b0cd424984ab0412133250ac335141e2422225c4270895133626685bb8b76142424b4a138ac208d22dec5bd1423142c11a4a0f9346162424b48ff814601ca194c4ab11fd0bf60e58427065104ee0a1813a818f036417e80c692270f1c0ae438f871e244a500c2930866105c168859903ea280415a43dd899e077425a83dc88e30fa4238821e90ab049442a49838932260c26f43b5808a011c1da4a0d839608da4fdc20913f50c2e014802d0615167e20d83a48b3b257c2ce43ed87da167a111c1930445282e17c848e941307840124a0789261ef24fdc49313f526c622089b08f7b12a43de4a0580c20f620f3c49303cd280e2ae88e287a310fc11483d09403020c040809086b30a6c1ac40218042042a4b8c41712e121be41f886f0256231202dc05d00b6086a4fac9f50daa081438749f5841227d24ffc3c30f251486240835c811b148404649fd8312086a4fdc4a9066213324fbc9f70dae0814388487b87fa1004202887a93f30ef43c149f784160824355434b85ea0d2a4fac20b0d5127c620c845e82b312c4497895f13120f9c498413b8336056409d4449884e11221abc9d302f60d5c1ac8301054200924e9c2ff053e0d524e7c295010a274a2d8c4ab0b6126ce26e85c312be12c449883e704d5205e2e183e713e1185e0ca8419080d09ae30b8988800309ac000480f8502273a386c36b0e190906023824088d7126440b4449881611221f1c3e308d517461b2880e85a703ac2e8407d813601f20c3c17105a5051e0c38146907b05a44d9433b882a0cea13dc4bf1079023604a808c837305f40dc422789aa089a05fc039017d07d613d81f492170a140fd4233839608ca366c1cb121610ea2d8c2090995092e0428391052a16c415c8407020e042412586cc846708cc2c949f387e6173c26f49f192be087a4f7c23d075d27b61ed83e1139925f625f83b480170a341a14003831225f2000c03f0622002c00180010a5e03524f5c03b01d2144a4f4c3f505ad279e22082d4828f0e7c0a349e5883211724f1c0a50cd901de0e1840680eb01dc03a840693c310cc1498417080d277620b82930b3206de0db80a500e516862d0844a8893072c22443178626049c18b43ed871e108c1f649db828604ea4dec2f906f60d52062c42f075d030e06280c280d301a44de49c380c2017409849bd812a01f24d2c27f00cd263e151807c914b01ac04e89c31149113e22783d884b303fc1a1423b847609624bac287049d08f611e827b0499229604e88a492db01ac03e496789720dfc2044965807e2692008c011002a019a491c00f0026019a48ec05b00be0d0a465c18d07a92296153807c8adb09bc04c82a700d215b4173487f85120bba204c43d081106fe24884dc836f06dc0df84068ba302dc0f280ca84bf008c12f815e8acb02f42e8414182d204cc0a040038aca14540018258902b01bc4c7480b888a1f4a3dfc28905a11eb614483428ea70e4c3d682470ea61ebe1dc87508f5b0f0c1dd82470e9d1b46063898e8a8f151c400826f101519a606580090279182622983ce814302844de45a380d601ea2a2c391072e151207dc0fb068515e6016802b0fc1151e13b82730ff113ce09985c0875b0ac412843a1805200b43d9413f888a04fa192c391072606341ea8063043906161c8839703090c7e07a847f09120c9c15f832484430e441cb8187028d08664018305102907ee1c88395049d04fe0d781a4815702ac09f4185830a051a0fbc58507e608820bdc109020e009206ec425094a262205fc03b106600fc42680bf01ba214a05fc0f1105a00fc4268305109609ec078882d017e00fc426823d03ea0e740bd885883eb08f4127417b817e00f442382191092131c304830503ca212c42283a1049d037607b831b04fe0cfa060c29b05ad02fe42180f3007a211c01f884d0f5e1eb406e80bf075a030406d40bf807a211c01f884d0f5e1eb44688021003e02fc0b0831d00ca098a06ec84301e600f4423803f109a1ebc3d681f903f607dc0fa817b01ba0c7618e831f091d05fe0bf816081e303c42794543852a0d52231c5b30999118623183ef08c1132626e8203099115061bd8408889b1134223453985f20c8228bc261097a0c8226dc39312e9125e1b48386860726241f3821e83cf151c2b585ad03ce0c0c266444d8ad6168a19dc3c7085e1162187c763049a08f41904233934e08ca172c5790b690b66057813085a7079409e40c1818202fc24742a98526110443f41d183a2143a10cc0f502fe07d410c41d18a3205440d58090839f0a2c177844f089a101a0e6c41507a906d616982d8834b145c2a181d080ff2474464891d0f7e) (ReplayFast.packedGroup 6 0x6360c68003055a07ea10dc2a304a107f613982790ff505063f081410fcd05fe1c9839702fd063618f818d00060fe41f8821b09fa116c4fe80f903f9086e0808003043601941a1431f830a14040c683911036200c3f283990f121e120c6c393000606341c889b707a90866146800b00c225320afc18d0e69000e27e815f0006206a0afc32502bd07f610c87b682bf057c27e87dc831310041f881a882bf13ec1c98397063e06240be81d302bd06260c484fb08fe122c0fe811f0ee90c7e0c4840107e2047c0d4418989f61514110818883ff0e4c1ca831b04c5000e00181ff037213f418f80f30fb90c7e27687dc83ff13ec1db818987e20fe45264003876e0fc427d83f9149a13f400184fb076e0fc41fc845903421f941cc880301630a0c0fd400389f60edc1f883f909fa11641c883930f06000c40383a70fd207c43fa40038722191c32280b1031211fc2458485072611ec13e898b00060c7c12041b988fe122c1c9839703fe06e4100477588020fc40d481d3045d063e1cb8395031d13ee3ba84fb139a0e4c3ca418f82f6063a3cac78907860ee43ca478987220e4c4fc87888f2311fc24581bd037607f23c6c7db10161f223bac3910f0a0e4c3c8812d077613ec4e64767817a205239cc43904c225f239ac28b12991c8614489848ae30fbc4f44463894a0d9c24983350ae2118a384c49109911a4e14d899488cf10f414982da833b264c283819d08ce214225bc433008e010414989ae886f10dc25b83b4867f0134028833e8acb10cc1fa82bb08b1154e13f87be8593129c16444f78086011c195443f887e0dbc39c448f8982077c247443f86da23343904227817223c20f7c047134904b639a8799122a170c497812d0f362624096836f0f35053e17c8564825b140c47587750a42040c4758775029e1a4c21f84f70ece0db427a870901a604b4298894b11c5053e28282270aa6152447587750ece186425d84b70e121e340a781ee844f23ac3ba822714021c22113c8eb0eea089c081852093db0cbc49b48eb91d60d9c1b2879b119a1d9a475c799122a170c4d188eb0e69153e216854e932b10f416d4989931a161c2758999085a1c24257878d0d26258c3b3430385e612bc181438d871a103c4ca89d0929b0e4c1c883d48a9f153c4c48469129926264c484650a9d26464d1892f1321272e26c8a0a902f110c280426b93da09ac40b84dc928f0cd4197876e83db034c0f646f38b1a1bca172c29305c91506218822b0a81250e19a8144896728b425948eb820a251a445c4f11115233628185048857231c27888c4875310ac1d442b58566048c15a471391d60e6446645778b7a1c4a28bca450b9111ae4a08517147215ea123c24702c615dc2354571934615c2168c25d05a10f9e1b783e684f715ec130841104f603644ce49339266160c4a143e7931a13ac1f389ca928f0d1c23989468d0b017c3424a5b85660914183c2f3060d29661b789268a4b02d40728524860f0cbc183454d8a76153252bc32f0ed9295621285c3125e2632529c425131929462e28976949317144ac497b92f613824e0c3b9149126fe4df89718b8624522d6c4b10b591e1e1be8a2e837f088c4e081be8e6710d44b845a58b9a1692398c40b09c11ca612e832a8e3f080c0b14717930e24522cac36f0b291326253840b077a13222e8c3bd07721e1a2dcc5b90e65165624c8335094a16522dcc5d10e3e16e438b83e30e520da447687308ba316e438b849905e60cbc4bb85d10b1a1ca42ad8307048a273a2dcc1630b86268c528872906d216e2528c1630b9a14244bb8a310e3d25de1b689769357104c2368465059a067224ac20b092a132a1b5c36b095e26aa279c19b1361096e12d81b482d305a42794285850a00d402080a50005293e45c88c3060a2182526c4fd08b5292e2e48914944b0a4c17482b2935b0ba421989ac9263252c283893107c213724e6c391139926c626c89b092e313644b8493b882a24ea2e3c4171449074601e81d083c712540f1444d80ba0f621d7c4b7075d0b9617482d085930eec2e382e50591108e21183bd089929262118446889b11341644a478326087a259c4b309bd16f610485bd14851b2e523836f0d9515ee25e857a948f175c522c56b14850d364a589930699085e249821694870cd4249832880b7016c4b54a2988660b5249dc42f145115d62ba83848b0310cc2c0434d92760d32520c0d30ebd101620281c48d0f0d9c0ce457b84c20caa255c19503890a5e21783b28103020414b82b686f70dec27b4315862a0dcc343857a84d727b4135431589560cc41b98314819b0054066452186fa0a6c2908618947f106422d496189b20a6c1bc894f1362070c0cd896104ba05ea51ec40b09b9033602680cc947709741214a3981ee002a2e3c4930b8d159625e82610a2e159419549cd87260f3c40d4313885e12fc18949bd885a064c4e646eb92a204444a7454386be150a1aec48d14120a7c1ae42a182120a841ae4295852a26f2189c4a906620bcc274856b06261bac50349cf86be273a4bdc97b121128260ef8a08946f0b44053866c86f70fec1bd4a358972123a519c2f905360d561aa811706b928c64a7811712a10dee17c837b06b9150625c8540945f0a6c1ae4a2d8206253a1d1c42f074527be17a8a1287470f1c4f783a2942704141ba892b068d)) (q (ReplayFast.packedGroup 6 0x1641a1805500a600c401a8131149d01b6103850280d70cd4264406585f20d5201ec28b00f100261c88393001100ae1368514800f115c2814005800e01bc002400780ca00141c883950f5225d405887db00f61f140b9802b0fa609dc047890b0fae00f43e4809f000e27ac0494007800e1f0428e87d907220e541d682510f460a8c035807c807b1f4c1c88395007a027404387a2807b01ec3e280c90f8e04cc052808f12161f5c00387db0fa609dc0b9802b008200d41cb8395007a1e8c036802501721ee407481d103d207ac3e580f913f900f63e3803d0f821f6c3e982770f8a05cc0158391072a01ac05985110a36263c12840b392161f5c074809381e21ee2047c7db0fa609dc3d880930f460274059808f01d603b43e582850fad023e03d87c501921f1c01e87db02e600ac1c883950a22146c04787c1043625b2047c0a5011e1f32059c09300f60622049c3950722021e12882b10fb101ee3ed81850f9605e405887d304ee0e441ca890b0fae03bc263807b03461e8c12881f5013a0a8c3e8803f0b6d01ee1fc83f10f1a11740964065800a02c4002808707f20ffc03282d480f30e441c9845508f101be34281fa80cb0e440fa40498e8e041438d4005800a1ff2004c451079d001e020806e800b00143d9811d0f9d001600280490fde05d40b887eb03421f82002c07900921fbc07580050f7602d400487a500ca032c071800680cb01243f781e5034e1f82004c0050f7602d401d80790ff201243f780eb00521e841fc839107e2027400380cb03ca1f840d0813504421fac3f382011002151c22e81eb088a16dc37f81a50e160a940d881ad0719001e05a803b0ff201243f780eb00520e4c1ca85230a5214ac28a82650a8e09a43fb8263061a03540f481eb04f21f9a002c0790ff201243f780eb005202dc0328529000e00143d580390a2214dc00487e103ca19a2004c0790ff2001c05b80050f5601240d087eb00721fbc0758029072204d411087e7027e2002002c0790ff2001c0328529016e010c02487ef01d600a41c880930fd600143f080330ece1f0c09a82210fce20040d3807b0f4a146c09e400580ca14a403c87f9000e02dc02487ef01d600a40f280cb000a00242e04093808601243f780eb03421f840f282d301961f0c059876700aa278c3c880da800f01243f780eb0126027c04c809d0fd61eac3d287cf000e01b43f381bb0121019603c80e300c903260be81bb02c9019603c87f9016e01243f780eb00520fe41f88515007e00f401c87f70fce1eac064806504fe0a040b287fb100206ec26387eb08ba111409640c9805201e43fc80b700921fbc075851500721eac01f87f703fe0b3c3fd83830ffd02de132827504d205243fd40798f9e01243f780eb015e01e400387e702c206e404bc0f3026101e607a87c3016e01243f780eb00f2032c294851f0fd6047c09e87a480f303d43e180490fde025c07580c9005211fc244848b090a0e4423d81e50fc200cc0d08221075604d40d387eb10021f9c3d2809b007a168c28e851312ca07f43fb82c100f1025e1c8839302ce05e40ba88010fd6115414583d280931f3c0868048811f06f43364049811e146c3e180970f4a04f402487ea827b026c2d1410d82221ff207ac1170ff9038e3fc809d0731025e08f87ce811f023c0bf81f10fe5023e3f3808f0f76039409e8029007a03d428880e3012e1e9404d87eb13661f3a04bc02f0fce023c3dd80e5027a00a401e80f50a220324244848b00921fac04b87cf0f560104036810d0da103d63dd826501ea057c1d0880081eb0e441c98150811f023c0a087ea811f0fe420081c902aa071404787cf01ea04c20aac7f301c608aa0a8c8cb0a8d050607a89fd01c7038c0f987f2827b05ac0b787eb064a2002071c1e90fce00f429f852d005211fc2458485072611ec3dd80e5016a035418680490fd605ac0a080e300be024c09e82410a221eac3fb81af04aa05520a0c0e5016a0354186847f091612141c9847b00c6040412087fb13b21fda09ec47f091612141c9847b00be024c053824102d21442071c1310f9d012602487ce80f700f40b78510800f001c0d5807b03d208ac3f9407b80f60c9440084c701761fea03dc5450fc204cc0b683b90422153409e4007800e038c27687ce800f061c0a0818b02da00f411381a30f4a009c288850f0a3614640a8800700f5089e01e87e10af204cc29e4141828207a40f582270f75062e1c8839304ca200c0c583c50f7620042a383a184da1fdc15f82c10ffe04ac3d541698ff209a43fb4141834205040f587bb0f661f840f280eb074200f40c3880302d20f161c8839304ca07f40c5880083fb09940fe826d029307fc3fb41418f6603ac1d0816d029200f43f0813303ca054429f85190a6e152c0a08211030e0c9428783c510010ee62a287e103ca114a192c39107261824401418782da0ee43f08133030e1f3c28c832502a21eec102845b017202f43d987c305a614a429d883c88b707a40f588d10f75061e3e7853507721f84099818708a7046c3d943b983421fac04d83998f9e047c3d2418b8316114c1e9432582da07ac0a8431f87760ee4096418d8b9e142c11b400389fa000c0c689f70fe105861c9839702fa058205dc0ff09d901be0188397072a01bc05d8024855b04141b488e084f30e4c1cb818102c1) (ReplayFast.packedGroup 6 0x121c0e084da80df081c0fb800a807704140374029837200a445f88ad10c222cc413889b10e602740ba803b0a3a06b429388b905a60522103c21d03ea0394144834301ee096408b8206843b07d4072812110f9081e10382c50365039646e81f5118d02d607280b4843710cc17240c98532032207cc41d01f101ae249806a84271d8c11e832a84030ffc1fc82d683a307441004211815e21fa103c89b10e6049c46442018f5e1d320ffc873119204ac4214187830e01ca037c2f500dd07f620585a1147907ee14989e680db01b444f41f781ee06ca0e0c1c100e507d6221850283e7218c2c541f187e20ffc15941ef832e03a20f0c2e10d5907461e183bd0e91004600889230215073e0e58150838b17444ff8780837f006c0df41b98372216c073885e8043007401041bf803e042a050c3d1014101d603a80248377028c04b41b981d60394435407792e601dc11541b391360356421812510e5019e1eb843700cd02d605a80d4805700fc01541b1882e28920d7c2a306c106b613788a4831f13c427e415f85ea118a03ec2f502bd01ee0c7807d00f5063e41a8865025622620c5c195072210742034189852610e416a418783860af4203418585220d220c0c15b0b061a1a0bfc49b0b5905f6252849482f70dbc52941798aba25a20b8c1db043d05be1c485c509c105ae31782e10ca905a624f81db0605018e03188d280b3016422f416786d226aa0b2c19713b5058611f824e819f009c04d8514813b02744b6400f85f2253c1bc800f019d057e0ad83670dc1056e1b385db12ba173427584af085213ac4c6858708ca0f6c21684dd0f26055e3b6869512c61c3a0aac157079611d20a8c237134e164a09ac4bf08720ed439c82611282056c0c0800f090e03bc14e841105b60a2c053807100e6073c20d844e801f250439c818102b6098425f8439076a04d4190857b01b203dc076800f05b5053e20584e11432173a0a6c82310560c44414414b880a279a0a4c39f1145050617a830a801f003c390413f801e063a09ec00f03dd04d6007827a8267003c2c0411f801e258208ec00f14110436007835c81fb003c1ab40f9801e092a07ac00f02f503c600789c681df003c48640ed801e2672074c00f0b4d038e007896e804b003c0124067801e019a06dc4d71469014e07e80528167100c05940d1872e123a067c379029d032e133823a81930bec51d40c786fa1a4a060c1e1018d02de253842281670fdc43d40a588662772048c30d055d023e24d89f2811710541d1400181d20002043c753000900de11f8974806b141c4a581db07620f8410f400d8082011c0da836300b2003401a838105360b544f38433087200dc2f786350ac613bc2eb85d50ab6141c328849910a2296c3134037808e01040da8035070220740208047001a06d401b83630852175428387310bb614244d0862a806f003401a8047008206d41c0829b05aa10e4319836b0baa141c398864a806b003401a89510082011c0da8363127a190201aca21001a010402381b506c600d41488037093a188a036c88f024a215a01bc105125626ea01ac61b020a284c49588e900690036006862f00da0fec383400d80da10e432684330caa11042fc85df05c2021c4a8863b008e011401b80410086221446d890f109e033c068814d0296095412b808b0019021e03684330caa103417084390c9a11042fc84210082011c022864309a60a4446d890f109e0e9c0d983ed088d01b60208047036a0d8c16a8293053618bc32188cf0cbd01661f783f505a9015e026804b02610156398898706d5014e4e48130806b11b4239892d09d500ce1b7895514a500a60148027104100c60078483091a13dc51d8024805f1264166834a801f0294017800f0ca61974205806d0bee016421d85cb0ae6112422583b7014a194c03685f70396014c02b81d7006600d417084ff0c5a1c4c0598644801f01b402a85f1001e072c018405580b200c4007806d0396082c2f980c9087500c6017861f00b200bc327849b00da27cc2f6400f80da003c0298091005e015c0eb805900aa00c4019813110ba22a441c88ab114204ac0f288690426229a02cc0a50c1e10f4043800f00da014c048802f0c0a17840e5805703ae015402c8131115a22ac278836906da17fc2fe80c107c60bba043c06d0bc2014c01786050396015c0eb8055026222a2017c02f0c0e00bc306849109be00bc3068491010e17242b5806d0bc217ec2e1895f148e11bc1184087805e181c017860d076e021c300840f014a183c03685e10776180c1d7825313a202dc2e485c30986131c274895f0bf606fc5238473062e023a05bc02f010e1804065860c810f00cc01a8086805f015c02a821d016e00bc03685f1093627cc310402f841600bc065c9d1019328442e7402f806600d40178087041601b42f582350abe252c2c9861c805f082c221806d00aa014c017800f006a024409888af1166209441d84510ada22c205bc657041601b42f98a1b0c4902960528657014a189425280b7014a26f40ed860c816f029403685f2816700cc01a859e8163064c2a740a580da02942f88621085a064c4df40a5814a01b42f181e70bc1029625287170b35024e4af892f07cd023e4a085fc810f10541d2407d82520494438407b9082049c4174079912a0cf4436406f83ee0d1a036c06d00aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c37c86590c82233c3144197885213ac257863280f313f405d8197009a012c098804109e2010c03c834f1169065e05d84f1009a012c098801500260104021810b00f1063e1b0800c80f7010402180790366063c03d416d8886012c02781ab0396075a0a3c209040a026a09ac041008e02ec23381b68247107c0758199032d046e1b285be822713c448d401b8832136400d81228137026c36a40cd86de232204dc6af0136040c06686d7022604661f985cf122903361b7855081371abc04d86d7016b024c4b8409b819a1b1405a837b0135044e35780b50446238c33284f50d4d033635781130dae041406680b506e6141435f411387d21aba05ac0b50d5d039e1b488ce816b02d436a40cf8206143205ac0b513061b12066c5570b52160c2d240b5816a0df427e40b589fa02d435b86d5017e1afc25c81630b86257c1b8860b0812253c08c81030cca088c35740bf94a2058a05ac35f0daa13f414a809b8d7e017e1b6830880bb028c05682ed0866017402f81cd04c2016201fc36d112100ce17080328057258c09a40179086005c424804b12d5005e0228043106607ac01f801700560864416402b8236210a00bc113108a069c00b8113108a00fc022804303d6211c0b6883301ce011c42680bf103e009c066882d016a14bc0d082110136033c015826710b2051c425411380860794416811b022606ca01fc0431066011c4268311007e214a0ebc1d70421086629280b4842322b409088ee840f106400d41d183a20dbc10385d50d6e00d43aa4207931a26642c3842d0ea21bb44b1868083e30db44e241eb908e07ac419400989d200220f7c34f03650746386819a838308140d1c2350abe141c48a419b8d661d0c38a80350abe08d41058740830706640c1419389321c642cb872283131bf40c3c5bd0ef503c607682d10049030638f89fa8173009407880b9018100be082849903b6137401785c307d616720bbc68d03961dda001c0030311006e001801a82e7000c47f4133800604ca091c0030245057e00184f28293000c0cd413f80060522010c003004104f6001818680ef000c03b40db8006036a08fc00313950466001811e81ff000c15440fb800626c207cc0030c2d03ce00189e0814b000c05240c38006030a039c00300e503ae001840681b3064c43b402381b203c200ec01d00460a7c0744087894e08341e084ca80df07e4255822e805b095412b4029840e06d2002c4d9000900261b688e4800f09c40f7400586be03e2001c00300a201341a1800880070024003813f000601bc07f83f907e20d0c27680fa8007001c10c881900de001412283ff07e2000c08c82b90f4e084401482a71011000e003881900de03fc002824507f20ffc1c887b5123a239c1a18339027a0a24186880503e22024014808705c20b8c0168773025a03ac0af855306fe000a004c06f02360022065c0f305b100fe186833e805b00fc0028007103209cc01682a701961e9c2b3850f02ee05cc3f681a30fc501be00387d880530e4c1c881d10e960c7c3a74009800e001440983050f69001e0908009000e00a2004c3ff038212241aa80090fba140c037836080131f74004802983820ffc24483550051001e00387dc838304843ee818f0f9900a6002824507fe0fc4014414b8882052a0dbc05100960bba0c4c2cb08660b140db845e81c70f3c0e083d901c60a2c0c44263859e0c9a099c433080e0aec22f401b8036004c00c81990265073623081cd08bd097622f8461085e0f52059c26301650966219857108bd03be01280ef0e5103c6191804701e1092e12586c4840306d4100831c826b0e4c09a4197832e03ba12bc69f04121afa12ac20504161bd2128c2051405093e2de86a2849716f435040f78082011c07b423f847e1a8410486c4846312bc11842418922126c35f423f841608fa118c4b1046108fe36282050df508ee2aa83a88463129437a42278d521b2c36a421b8b8e174c10d4221840a1b320acc2f302b1087621784bf0792279413e80c482b3127c238415382b208140a942078aca28a20ffc33514ad07de03182d883df09cc1338910838b0fdc1fe845c8247136414d81ef024506fe24c81be831711040c541c180be11320dfc4a5066a15d20dec22f116d066e0cd8732837313f40d941ad918223141c188bc8307065c012414989b226a2091c419133d02f64468855113901d64418893074e21e2010c1bf004202f403a41018856225c094883e81f70a34144845c81ef10cc16d40e58aee1e7a054c375015102ee0208047036902a643189330baa0f94251409d86d20ab4234814480df105c268403d84ba086a005c06f07fe0fc40058005048a0ad422188cd07220e4c22184ff101a02744e6400b801601bc0fa803d05ba0e441c981c90a0a000c212881b00c20712037c06f12ce110c27f800b017622da037c00b017601bc22180a906320dfc1bc84ff045e06f40fd8361118d02a6221806f0a06002c05d8505045e06f40da831b03fd027617081d080df110c0058289015207d43d680ff03061f7c154406188161684398400b83ea002a014c2b506c1002e00580e502421f72005c0e50242039408b81f501ca048c103828d01f6110c0058a05020203dc03088bf05c200a2030c443040e0a34005806107ae12f407b8a05123a21fc40789970872106c03782c50656) (ReplayFast.packedGroup 6 0x11c48a85c905e6133c1868339065e12a40f1881102421f52023c047013616f434f86a90662124c1b68144808f026c2498335008e1ac434d832904062452023c09b066a16f4354809d0496011c3528709001e093a023c09b017602e404e80470495027604d85bd0d520cd404e40bb813602ec2ca86b08177026c25284930d96089c1a2824b06de23cc0df841305ba207434e40b98b7a1aaa05bc36f06da1dc2055c4a7042d029e38c81d10ead02660088042803f04140bc4019832203ea008c01f0032030c008409583ba0bdc1b98105069a14c44a9408d8982047a043c03f00a1015609381291061002e0058338809f1c0c02a804f0dfe021c378808d0dee011e0238540811b0da4476870080ab0154382408786da0c24381404f810e013c3784087811a021c1bf8704809f013c381408d810e1c140fa807e810f1c0c02ac6df00aa1ba424c808680ab0fa437b835f07c61bc451180550111021e42885c3125e0dbc1f48a5914a61bdc33580470dfd01e610a88f880b320dc0958866800f135c00340238032007c260802280630ccc02c4001890e0002009c0130061012e163804a80c7110c0314069811a01a203ac8870b21016e24a82030cc500fe01f807507a21b9402d8725096a01e40f6405b807e01d403c83d10dca0a8c39d820914620d8447b805b118901e601f836d0e4a0da4518872c80eb0dfc01f873b06fa1c94396833300e900fe04386630b9a142403c83d1007e24e433185c90ad60da452186dc810f00fc073872a80f30dfc03c803f807e135c14d80f880f301e405f87230cc617242b583d114861b6a03cc0bf0e3a0d8c467406785c20e240ce858a807f140c01f806700f213d404386e504120c344e188d70666235447a40878dca034c03dc30d0666230c46f887280cf019c01fc07900f613d4371830d06fa1484070803e80cf019c03c407b80f61cac03c873b06e60c34151819280f701e427a807b010e0c54372408780f6046c03c407b80f213d436e80c10e5901e6282872500f2141439140798a0a13d436d85170cc501d6507887480cf198c2e6850906660db41c3405180a219dc1b683090cf901662dd893480af261c4ae40518cfa014402b867880a3014433f80590cf6198c515867480b319ec2e7850b128a198202bc9150b9a142450f867a80a319ec2528051068a19e2028c717001e26642dc404f94a21cc2026c2e106d20e242bf88fc8097029c09e4047832a04fa022c8811116222201ac235006a157a000c0010245006e000801a808700040c14041800202e2019c00101e10076000801c80530004077402180020082013c00102390096000810c802f000407e40058002001200ac00101e9004e00080ec80230004074400d80020092003c43101d50006000800709ca0104021805703710006026804b0262003400384e5008e00441a788b5045a08bc4948363000e000416e83890b120de4497819680230134025804f00a20042006c1030082010c02b886f001a010c003800105ba011c00a8323002612bc1bb895509d50056003836f065a001c00082dd070a1624497899112ba1902009c00700020b743188375132226e2006c00106be0d4c07b81b6800f003427e8006801b01340258131008e00540098041018e042c03d4007801a000400382e9008e0104063836100b1001e0238041018e141402c843700020134025804f00a20bbc055813505460aac1b1833f00ce00cc00b80070c91005e19f80010096014417782a3008e0114019819f12ae001e2058041002e011c0228043000e18cc3188075024a25ea003c041002e000416e804700860534013809500d21474003863d03e62562003c047008a010c46c8075033e00a400383bf13d500ce19f8047008a192c31c832f033d003602c8611001a190c32f800105ba126c01980790c9a021c32a840b016e196a043c00d00020ba41b04079808e011403c83c7052d01e600082dd008a19544cb8a3d0c7617344a383650bb100ce006865f00020b740268047008a01040278647081e27442e58573035e18bc25b86551382193421c80e30765003632f800100660ba4317800d06f218ec1b182dd1492058a02cc001009a0b644634033801a0de4000804b00a20bbc1af863b065e0cfc48f400d85360004025805101ee0bbc1f1863b067e07c2000c05900f20004006816d006617e4020804d008e01140fd814b02d613b445f4033808e010404381fb006601640c74087806601e40008059001a05b42f485e507d217d2019c07900020164006803302da011c020881d0bce0a6c4f3403380f2000402c8033001b194432a804d00960114020804301760d8c006899706f21924098863f0852033c0d9400d817601340258041008604c400681ef0701016603c804d009604c400a80130082010c05d837d021606ca014c047008a010c48b819f062201d2000c0010082011c1b181b48003066403c804d008e01040218051005202ec21984b714520edc02c828f0536068406a843706fe13b41a0866f009a01441a08041002e011c021819b0c6e18c43198491033a230c45f85b510e622ec04c85b1010e000206ac4b7009a0104021865b0c5e190c24884ed10a2170c4d180d50691068602080470866016405d804d008e010c028865f06fe13b41a0866f0c71066603c84b70082011c01483b71452)) (q (ReplayFast.packedGroup 6 0x44c4804049865e1d7a01ec0c1007a1c940268038807b00ac01c803d012a021a01ec039081a0b8417e8874807300e402480550eb200f4060819a809302fc01c80550eb200ac003874700920da451388e2807b015401c8759017e00ac04a807f0e8d00e605f803900aa1d5c05c86ba8073126401e800709be17242b58021148600e43a2403d817e260c24c80bf00420774205893109f2157c081806f09661e1c0cd82f1007901be4ad86b480ab015405a80be80ab139405386b903ce02fa029c05311f5012e3ef80fe808313f4044403f83d2008201ec3dd004100c61b7804e804f08bc076809f00de03d2010c02b0062008425d800108120d8c24c805f1286023a010c02b006212ec07180010452009c01e891500be173404786830a1224e40a78363004100f64c18369019e01442858a0d0071009e48a85cf0a1608d4013898306d2233c05f402780be023c10586bc8043024426b80a501fa0494050812702890006000850503ea259c114837f0976038c21e84d701a605241b0803d018e008446e8023061e042c0648055004e01040fc80a30195008626b8101004221ba01ec04b02e601cc48e81ac80030dfc4b3850503ea08a421e84d70526030c04880f3007a02940508071027e049408e8027073a000406d403189ae01dc0fa807512ce0dfc01f8031015500fe03a896700ee07d40158983007d02ae03b801d0dce01dc00e86fb00ea259c01589810b9e142c11a820d041e08dc2e685090c2618540fa822b03560cd41c582e305be069203ac077003a00ac03a84910df6260c371407581561b6c37180750db902ae4c1805f0ddd00fe01f822a80ef085401688b3024223e2018c29301fa02c403b402b820e03841b4802b020a00c40ed803a8063285404d402b81c21cec3588335092e082c018858d0e4a15ac1bf802b015616e2083c07f0e1e1bf41b48a15020a1b9203fc00706fa007403f40e18976038c39684bb01c2038e00e861881c31dec3638a1d01c61a3450b875e8197032c0dd82008087052c34681510d8d007627e81f5000f0df4021835901c21204021801d06a211f400340e18f0e010e08b81070086038426b80d30211010e4e9804282130a6c07540a382ca1282027c3690efd00be51b82da8053253c1bc8109005100b60a389f50932011c10586e3009e076c017802d096608fa01cc369007101ee051807a818f031c03d40c3818601ea01fc03f00f5001e003807a80bb017403d401b803601ea0a6c31300f5052e22181768007000c03d4149840e01ea099c13300f5051610d807a818b031403d4141888607da09fc1c500f504f60a4807a826b28fc03d403d807a01ea098c9f100f504be0d8807a825b055403d412b88ea01ea094c9ad00f5049e49d807a824b16ac03d408b811601ea091c91300f504762e3807a8237275403d4119944601ea07cc0f900f503ce079807a814b029403d4111867601ea086c1d500f503f62cc807a81ef15f403d40f5838e01ea078c3c700f503be1e6807a81db10d403d40e9886601ea070c43100f5034e20c807a8163105c03d40ad882a01ea04fc1d300f50276175807a81230ba403d408988b201ea035c6970d320da4347800f00d61a42008c4d9002101be037822c80831304020407b8a0601ec1b18089021e048407081bb01390226044807b06d2024404f88c7022e148204fc5050eb5024603d836f06c602240568a330ed501ee03d849909be17342848387066a04b201cc49909be17342848387066e0e242e7850b046e08d40ba809f0071022602f807a805f041401781db07c20f7c1128559069501ee03d87770e6e041404489091346162450f812c811301ec1b4877680f7024421f807b016202244a7810304a21b4a058c0b106de024603d837901221e7403d82f9129e11ac081878f0e6e10a42ea894b12d21b4a048c8cd00f7034c3bb807b0e160244058c79d097602c2069c76913da1cda048c70d0ed101ee0f48769065e04b404480d30a0601ec46b809081cf0e3c3cb40af916e04444834025891a0092056c36f06d21de2051c0af015a028c12c40e3895224d40ac85b480730da4431858b071209d406785330932245446785c905ce156c2b781410a2627ac01c812e81c3223c4928127113d03562e785dd1291033e2c285cf09c501d61998074818f0bac12d406786d2019a05eca550e61026626b80fe80b303fc0284055817a015402c40078832135c04c8006807f0dfc4b384d7007e02fc17480f30386275a061c37f0b3102c62818618811f1db404d808f025a10ec2e1892f12be030c3b783e70e45023e39180c30ede1db404d817f0dea090420c808f0ec2103c0588689032a10d40e9899b0eca055449489b5043a0b0427e825c811f1c8c061876f0eda05fc37a81db04d612b43b28913011d030e3b681190136030c08189690e45030e391876d0186260c3ae40c38186140c1be801a8187026c391876d006a00b427a808f811e1a2203ac4970b16264c28380748183110c46640bf8e321c6c356820b034502ee364877f0e5e1df405cc20b006900960ef83550542005c1a98024813b227c492812910ad013e02382f3093e02741ee830d017208c438884d7122a17242ad849f060e09142e1895f13460cbc0ed821f0b260fac33885910df6273c3768247009e0a6c0c540b983b60bcc24f85ae813b) (ReplayFast.packedGroup 5 0x3a426c80ad003a022c09180f101d611f409580c502720afc12f8015145d003600c800d06b600141af811502350036002801906be02c426c830105fe0be40748091023603cc09780010102020c1438037001a007409e80b28033009c19a8019126e0082020c015129d00060008040808b0004022403f800200fa018c0010061014600080ba809f000405b404d800206f2025c00101c90126000878a808f0004393404380021b0a01ec001045d00ee000873c805700041c0402780021e7a012c0010d31008e00087708043000439f401f80021e5a00cc0010efd005e00086d88017000400281b3004e22da003c4fd0003002c0028007000200ac0f481890e760da40ee803a801700040028007005613340c340018016008400081c1008d002e005805f011d002e0108a4514950016002836f000a02f4002800b02f6175c2ea85491296005c26c80230072107c00c83e301fe007c33389790d6100660bd85dd0a1617544a586a90dca28340b880190ce5008e005800509ca08b400284e5102e0a8c17088b70282240a00fc1d902a61c92005c00b002f005c39680050d8e079c3bd400b9462002a00bc005084a128c2ed8509143e01f4082873a8017001400583b7002e03741de85dd0a16007c3678a0d02ba199a00fc0dd0bba142c4a2400b8016005e04d873b02d2023a005c0dd0bae15ac0be8a070d81002639d817d0d61001600280210012163c01081e9008d00260028021001207a401e80470042081404c8235003e010c2b0835f052a1524102823303b21a2a004c005001600f400586b10042081426b80ff004207a4028822b0472259c2b080090e49002e26b800b0072126451e85cf0a16283402c400b80420a8c0438427039608840f08060800b001436c873f007a076c20f81cf0d32065407d80bb009e00ea002c817000a08b44838121116d00160058499147a172c2b98817007202142058017103a273c1af82dd050600140b0893f0a860b14087844b108601a44134017902e021420f840b01761cc44c183690b9e05bc285829305ba283415b80510242012a002c085083e20741af800505ba0ff421081fd039206a40a182c3002d002e20584e10b9a173c284850b00ce02ec00582e102de28341c58363128e009403582f9011a019401182a109420a7c09d800c808b00f43b880b7007f1cfc072879f09260bcc26a86d903b625dc2c6814d01cd007600e8110807b00f4005803f00720b840228817123605044614045865e1dc201fca31007a00e439f804d0efd00f601f807f018200f437e875f1482012403180df065e1d7c1b68339008901263af836d00720b8419c80491232))) (q (q (ReplayFast.packedGroup 4 0x56c2c18363002e00e40c08185002a231c17881030982017404b826300d9005e0028118802b00b403c401380020054009812101990056007803100021b1c3bd80cd0416014a009c3671249004600780310022004c4618121123d004e00989df002a00143ef804d01a606540994015800a027c0264013800a0432008c0051242232403d89de801f0a6c00786eb11ae00440ff89048023001426c80f90079003e000836f11920de419c81ff118500360008587000210a4275892712ba1e4c25781568003012c0028019001a009c007801f094e00740248015002e000412680110046013c01f4011800a1364074829b015a03ac1bc894f00820084081815f026e009401783a501b2094c1db823a8003001400e8049003200340088477002a02b40748029047a004c1ce83790426000429c80d70f5900a600c8011002e11f4013800f003e129c19a829b0192090c011804f04a625fc2b485b31269004600c800d003a01240088044802b001405680e9013a03bc0004013809e008c0138493048a0c1c2ad86f28023001414d80e909b2130417c8379129e047c06880110542005400980290066092406b87ad061d0076007801f004e00341648038801f001400c8027066a00340748039097e003c01184a9003a0124027839a803b001425f812d0536) (ReplayFast.packedGroup 3 0x240068051130600ea006c00506de02a406a850b046e072407b803902c6170c049872a8013001400480e90002124400680f7026a04c401c83b705ba21442e4856b0f7a003c0b38051002228c40218035008d004600280090002003407b803901d204d41db813105ba003c24888510b9a1424262838a801f124401c88510b9215ac3de85cd0a12016c1c4804306d228c4028400d800207240c6898080130dbc252800100120f6c27385d50a0e2602004c0010922015c26e4001801e000400486c70ef6079c3964009800a004c1b18001001a175c2b589ef002204a41db80088023004c000800f00220cb40158361000a)) (q (ReplayFast.packedGroup 1 0x426c829b01f2001401e8001000602bc00d400380020024002834f09b2034c090800300150026004803d120d002600280010536136407c40018002) (ReplayFast.packedGroup 0 0x7000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15044 : (runProg 6 (evenMask 217) (s15044,get4 s15044 0) p15044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h48 h64 h78 h86 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u86 (R u78 Z1534 78) 86) 94)
  have u90 := (R u94 (R u86 (R u78 Z1543 78) 86) 94)
  have u126 := (R u94 (R u86 (R u78 Z1546 78) 86) 94)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6622,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1391,(R u117 Z2748 117),(R Z4290 u90 90)⟩,⟨⟨(R u78 Z263 78),(R Z7260 u31 31),(R u78 Z263 78),(R u78 Z263 78)⟩,(R u68 Z1854 68),(R u121 Z2937 121),(R Z5255 u124 124)⟩,⟨⟨(R u68 Z592 68),(R Z7782 u31 31),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u121 Z2128 121),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z5496 u124 124)⟩,⟨(R u68 Z1006 68),(R (R Z2450 u79 79) u112 112),Z3735,(R Z5855 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6733 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1470 u30 30) u31 31),Z2806,(R (R Z4410 u93 93) u124 124)⟩,⟨⟨(R u68 Z361 68),(R Z7399 u16 16),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u117 Z1917 117),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R Z5319 u90 90)⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z7847 u64 64),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,Z2236,Z3384,(R Z5555 u93 93)⟩,⟨(R u94 (R u86 Z1113 86) 94),Z2606,Z3827,Z5923⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6943 u16 16),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u65 Z1700 65),(R u117 (R u103 Z2848 103) 117),(R Z4640 u124 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z7479 u16 16) u46 46),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u103 Z2010 103),(R u121 Z3041 121),(R (R Z5388 u90 90) u126 126)⟩,⟨Z888,(R (R Z2293 u112 112) u124 124),Z3501,(R Z5677 u124 124)⟩,⟨Z1167,Z2675,Z3868,(R Z6234 u16 16)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7081 u16 16) u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u103 Z1808 103),Z2910,(R (R Z5194 u90 90) u93 93)⟩,⟨⟨(R Z545 u79 79),(R Z7631 u64 64),(R Z545 u79 79),(R Z545 u79 79)⟩,(R u48 Z2044 48),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z5427 u93 93)⟩,⟨Z967,(R (R (R Z2395 u106 106) u112 112) u126 126),Z3616,(R Z5804 u124 124)⟩,⟨(R u121 Z1277 121),(R u53 Z2725 53),(R Z4190 u90 90),Z6370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6658 u46 46),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1401 32),Z2753,(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R u15 Z289 15),Z7284,(R u15 Z289 15),(R u15 Z289 15)⟩,(R u68 Z1862 68),(R u121 Z2942 121),(R Z5282 u124 124)⟩,⟨⟨(R u78 Z634 78),(R (R Z7795 u31 31) u64 64),(R u78 Z634 78),(R u78 Z634 78)⟩,(R (R u42 Z2159 42) u46 46),Z3337,(R Z5503 u124 124)⟩,⟨(R u68 Z1013 68),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z3758,(R Z5861 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6868 u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1597,(R u53 Z2817 53),(R Z4504 u124 124)⟩,⟨⟨(R u68 Z372 68),(R (R Z7425 u16 16) u31 31),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1954,(R u57 Z3002 57),(R (R Z5325 u90 90) u126 126)⟩,⟨(R u15 Z720 15),Z2240,Z3417,(R Z5561 u93 93)⟩,⟨(R u86 Z1125 86),Z2634,Z3833,(R Z6042 u16 16)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6991 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1741,(R Z2881 u64 64),Z4696⟩,⟨⟨Z440,(R (R Z7487 u16 16) u64 64),Z440,Z440⟩,(R u103 Z2014 103),(R Z3073 u64 64),(R Z5396 u90 90)⟩,⟨Z917,(R Z2319 u46 46),Z3575,Z5693⟩,⟨Z1182,Z2698,Z3876,(R Z6302 u16 16)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7190 u16 16),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u4 Z1825 4),(R u57 Z2918 57),Z5213⟩,⟨⟨(R u4 Z555 4),(R (R Z7659 u31 31) u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u103 Z2059 103),(R (R Z3233 u31 31) u64 64),Z5448⟩,⟨(R u4 Z973 4),(R u48 (R u15 Z2405 15) 48),Z3647,(R Z5812 u126 126)⟩,⟨Z1341,(R u53 Z2732 53),Z4224,(R Z6446 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6673 u46 46),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1418,(R u53 Z2759 53),(R Z4312 u90 90)⟩,⟨⟨(R Z328 u79 79),(R Z7291 u64 64),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u53 Z1879 53),(R u57 Z2947 57),Z5306⟩,⟨⟨(R u78 Z682 78),Z7825,(R u78 Z682 78),(R u78 Z682 78)⟩,Z2198,Z3352,(R Z5507 u124 124)⟩,⟨Z1023,(R u121 (R u117 Z2538 117) 121),Z3763,Z5865⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6913 u46 46),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1604 u79 79) u96 96),(R u117 Z2834 117),Z4592⟩,⟨⟨(R u68 Z379 68),(R Z7438 u16 16),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1968,(R u57 Z3012 57),(R (R (R Z5338 u90 90) u93 93) u126 126)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R u42 Z2245 42),Z3462,(R (R Z5578 u93 93) u124 124)⟩,⟨Z1136,Z2661,Z3854,(R Z6110 u16 16)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7026 u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1763 u106 106),Z2902,(R Z4716 u126 126)⟩,⟨⟨(R u15 Z506 15),Z7576,(R u15 Z506 15),(R u15 Z506 15)⟩,(R u103 Z2024 103),(R u57 (R u53 Z3116 53) 57),(R (R Z5412 u90 90) u124 124)⟩,⟨Z938,Z2326,Z3591,(R Z5699 u124 124)⟩,⟨(R Z1205 u22 22),(R Z2714 u124 124),Z3880,(R Z6322 u16 16)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7199 u16 16),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u4 Z1833 4),(R u57 Z2927 57),(R Z5219 u124 124)⟩,⟨⟨(R u68 Z574 68),(R Z7687 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,Z2083,Z3247,Z5475⟩,⟨(R u4 Z984 4),Z2413,Z3707,(R Z5816 u126 126)⟩,⟨Z1372,(R u117 Z2738 117),(R Z4242 u124 124),(R Z6530 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6694 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1444 u90 90) u124 124),(R u117 (R u86 Z2783 86) 117),Z4356⟩,⟨⟨(R u4 Z341 4),(R Z7304 u16 16),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u117 (R u103 Z1909 103) 117),(R u57 (R u42 Z2952 42) 57),(R Z5312 u126 126)⟩,⟨⟨(R u78 Z689 78),Z7834,(R u78 Z689 78),(R u78 Z689 78)⟩,Z2220,Z3359,(R (R Z5529 u93 93) u124 124)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2576,Z3789,(R (R Z5869 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6934 u16 16),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u117 (R u103 Z2844 103) 117),(R Z4616 u126 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z7467 u16 16) u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1975,(R u121 Z3037 121),(R (R Z5361 u90 90) u126 126)⟩,⟨(R u65 Z849 65),(R (R (R Z2289 u106 106) u112 112) u124 124),Z3491,(R Z5583 u93 93)⟩,⟨Z1160,Z2667,Z3861,(R Z6174 u16 16)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7036 u64 64),(R u68 Z167 68),(R u68 Z167 68)⟩,(R Z1787 u39 39),Z2906,(R (R Z4724 u124 124) u126 126)⟩,⟨⟨Z535,(R Z7611 u64 64),Z535,Z535⟩,(R u103 Z2028 103),(R u121 (R u117 Z3148 117) 121),(R (R Z5417 u90 90) u126 126)⟩,⟨Z954,Z2345,Z3596,(R Z5707 u126 126)⟩,⟨(R u57 Z1239 57),(R Z2718 u124 124),Z3884,(R (R Z6334 u16 16) u46 46)⟩⟩,⟨⟨⟨Z225,(R Z7226 u64 64),Z225,Z225⟩,(R u4 Z1838 4),(R u121 Z2931 121),(R Z5227 u93 93)⟩,⟨⟨(R u68 Z586 68),(R (R Z7729 u46 46) u64 64),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u121 Z2121 121),Z3263,Z5484⟩,⟨(R u4 Z990 4),(R u103 Z2438 103),Z3716,Z5834⟩,⟨Z1384,(R u117 Z2742 117),Z4252,Z6606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6626 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1394,(R u117 Z2750 117),(R Z4294 u90 90)⟩,⟨⟨(R u78 Z269 78),(R Z7277 u64 64),(R u78 Z269 78),(R u78 Z269 78)⟩,(R u68 Z1857 68),(R u121 Z2938 121),Z5277⟩,⟨⟨Z599,(R (R Z7786 u31 31) u64 64),Z599,Z599⟩,(R u42 Z2140 42),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R Z5497 u126 126)⟩,⟨(R u68 Z1008 68),(R u48 Z2459 48),Z3739,Z5856⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6763 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1471 u30 30) u31 31),(R u53 Z2807 53),(R (R Z4412 u93 93) u124 124)⟩,⟨⟨(R u68 Z365 68),(R (R Z7410 u16 16) u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1924,Z2999,(R Z5322 u90 90)⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z7848 u64 64),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,Z2237,Z3412,(R (R Z5556 u93 93) u124 124)⟩,⟨(R u86 Z1114 86),Z2607,Z3828,(R Z5970 u16 16)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z6945 u16 16) u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1706,Z2859,Z4648⟩,⟨⟨(R u65 Z430 65),(R (R Z7482 u16 16) u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u103 Z2011 103),Z3061,(R Z5389 u90 90)⟩,⟨(R u86 Z897 86),(R (R (R Z2294 u106 106) u112 112) u124 124),Z3505,(R Z5678 u126 126)⟩,⟨Z1169,Z2677,Z3873,Z6262⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7166 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1815,Z2911,(R Z5204 u90 90)⟩,⟨⟨Z546,(R Z7632 u64 64),Z546,Z546⟩,(R u48 Z2045 48),(R (R Z3183 u30 30) u46 46),(R (R Z5428 u93 93) u124 124)⟩,⟨Z968,Z2401,Z3619,Z5807⟩,⟨Z1291,(R u53 Z2726 53),(R Z4198 u93 93),(R Z6386 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6666,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1407 32),(R u53 Z2755 53),(R (R Z4304 u90 90) u124 124)⟩,⟨⟨(R u15 Z295 15),(R Z7286 u64 64),(R u15 Z295 15),(R u15 Z295 15)⟩,(R u68 Z1863 68),(R u121 Z2943 121),(R Z5283 u126 126)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z7802 u64 64),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R (R u42 Z2161 42) u46 46),Z3339,(R Z5504 u126 126)⟩,⟨(R u68 Z1015 68),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z3759,(R Z5862 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6877 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R (R Z1600 u79 79) u93 93) u96 96),(R u53 Z2819 53),(R Z4508 u126 126)⟩,⟨⟨(R u68 Z373 68),(R Z7431 u16 16),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1961,(R u57 Z3003 57),(R Z5326 u90 90)⟩,⟨(R u15 Z723 15),Z2241,Z3422,(R (R Z5563 u93 93) u124 124)⟩,⟨Z1129,Z2635,Z3835,Z6070⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7015 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1744,(R Z2883 u64 64),(R Z4704 u126 126)⟩,⟨⟨(R Z461 u14 14),(R (R Z7488 u16 16) u64 64),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u103 Z2018 103),(R Z3074 u64 64),(R (R Z5405 u90 90) u124 124)⟩,⟨Z924,(R Z2320 u46 46),Z3581,Z5694⟩,⟨(R u32 Z1191 32),Z2699,Z3877,(R Z6306 u16 16)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7191 u16 16),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u4 Z1827 4),(R u57 Z2920 57),Z5216⟩,⟨⟨(R u4 Z560 4),(R Z7666 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u103 Z2062 103),(R (R Z3234 u31 31) u64 64),Z5450⟩,⟨(R u4 Z976 4),(R u48 Z2407 48),Z3651,Z5813⟩,⟨Z1349,(R u53 Z2735 53),Z4230,Z6462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6674 u46 46),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1441 u90 90) u96 96),(R u53 Z2761 53),Z4337⟩,⟨⟨Z334,(R Z7292 u64 64),Z334,Z334⟩,(R u117 (R u103 Z1900 103) 117),(R u57 (R u42 Z2949 42) 57),(R Z5307 u124 124)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z7826 u64 64),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,Z2210,Z3353,(R Z5508 u126 126)⟩,⟨(R u53 Z1038 53),(R u121 (R u117 Z2544 117) 121),Z3776,(R (R Z5866 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6916 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u117 (R u103 Z2835 103) 117),Z4604⟩,⟨⟨Z387,(R (R Z7443 u16 16) u64 64),Z387,Z387⟩,Z1971,(R u57 Z3013 57),(R Z5354 u90 90)⟩,⟨(R u1 Z814 1),(R u48 Z2248 48),Z3467,(R (R Z5579 u93 93) u126 126)⟩,⟨Z1141,Z2662,Z3858,Z6138⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7030 u64 64),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1765,Z2903,Z4718⟩,⟨⟨(R u15 Z512 15),(R Z7577 u64 64),(R u15 Z512 15),(R u15 Z512 15)⟩,(R u103 Z2025 103),(R u57 (R u53 Z3122 53) 57),(R (R Z5413 u90 90) u126 126)⟩,⟨Z941,Z2330,Z3593,(R Z5702 u124 124)⟩,⟨(R u86 Z1212 86),Z2715,Z3881,(R Z6326 u16 16)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7201 u16 16) u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u4 Z1834 4),(R u57 Z2928 57),(R Z5220 u126 126)⟩,⟨⟨(R u68 Z577 68),(R Z7722 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u57 (R u42 Z2086 42) 57),Z3258,Z5477⟩,⟨(R u4 Z986 4),(R u15 Z2414 15),Z3710,Z5824⟩,⟨Z1373,(R u117 Z2739 117),(R Z4246 u126 126),(R Z6570 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6710 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1445 u96 96) u124 124),(R u117 Z2785 117),(R Z4376 u93 93)⟩,⟨⟨(R u4 Z346 4),(R (R Z7306 u16 16) u64 64),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 Z2953 57),(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z7836 u64 64),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,Z2224,Z3373,(R (R Z5530 u93 93) u126 126)⟩,⟨(R u117 Z1062 117),Z2581,Z3801,(R Z5870 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6935 u16 16),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u1 Z1663 1),(R u117 Z2845 117),Z4620⟩,⟨⟨(R u65 Z418 65),(R (R Z7473 u16 16) u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u103 Z2005 103),(R u121 Z3038 121),(R Z5362 u90 90)⟩,⟨Z859,(R (R Z2290 u106 106) u112 112),Z3493,(R (R (R Z5584 u93 93) u124 124) u126 126)⟩,⟨Z1161,Z2668,Z3863,Z6202⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7038 u16 16),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u103 Z1796 103),Z2907,(R Z4728 u124 124)⟩,⟨⟨(R Z540 u79 79),(R Z7619 u46 46),(R Z540 u79 79),(R Z540 u79 79)⟩,(R u103 Z2029 103),(R (R Z3179 u46 46) u64 64),(R Z5422 u93 93)⟩,⟨Z958,Z2346,Z3613,Z5792⟩,⟨(R u57 Z1242 57),(R u53 Z2721 53),Z3885,(R Z6342 u16 16)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),Z7236,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,(R u68 Z1848 68),(R u121 Z2932 121),(R (R Z5232 u93 93) u124 124)⟩,⟨⟨(R u68 Z587 68),(R Z7731 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u121 Z2123 121),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z5485 u124 124)⟩,⟨(R u68 Z999 68),Z2439,Z3718,(R (R Z5835 u124 124) u126 126)⟩,⟨Z1387,(R u117 Z2744 117),(R (R Z4258 u90 90) u93 93),Z6610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6638 u46 46),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1395 32),(R u117 Z2751 117),(R Z4298 u90 90)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z7279 u46 46),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R u68 Z1859 68),(R u121 Z2939 121),Z5280⟩,⟨⟨(R u15 Z615 15),(R (R Z7790 u31 31) u64 64),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u42 Z2151 42),Z3317,Z5498⟩,⟨(R u68 Z1010 68),(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3741,Z5859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6782 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1472 u30 30),(R u53 Z2808 53),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u68 Z366 68),(R (R Z7422 u16 16) u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1928,(R u57 Z3000 57),(R Z5323 u90 90)⟩,⟨⟨(R u15 Z716 15),(R (R Z7850 u46 46) u64 64),(R u15 Z716 15),(R u15 Z716 15)⟩,Z2238,Z3413,(R (R Z5557 u93 93) u126 126)⟩,⟨(R u86 Z1118 86),Z2609,Z3829,Z5998⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6958 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1712,Z2878,Z4690⟩,⟨⟨(R u65 Z431 65),(R (R Z7483 u16 16) u46 46),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u103 Z2012 103),Z3062,(R (R Z5394 u90 90) u124 124)⟩,⟨(R u86 Z903 86),(R Z2316 u46 46),Z3550,(R Z5684 u124 124)⟩,⟨Z1178,Z2680,Z3874,(R Z6294 u16 16)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7173 u16 16),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1818,(R u57 Z2914 57),(R (R Z5205 u90 90) u124 124)⟩,⟨⟨(R u4 Z548 4),Z7641,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u48 Z2050 48),Z3211,(R (R Z5429 u93 93) u126 126)⟩,⟨Z969,(R u48 Z2402 48),Z3620,(R Z5808 u124 124)⟩,⟨Z1302,(R u53 Z2728 53),(R Z4200 u93 93),(R Z6398 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6670 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u32 Z1412 32),(R u53 Z2756 53),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R Z304 u39 39),(R Z7287 u46 46),(R Z304 u39 39),(R Z304 u39 39)⟩,(R u68 Z1864 68),(R u121 Z2944 121),(R Z5290 u126 126)⟩,⟨⟨(R u78 Z680 78),(R Z7817 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,Z2189,Z3341,Z5505⟩,⟨(R u68 Z1016 68),(R u57 (R u53 Z2512 53) 57),Z3760,(R Z5863 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6900 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R (R Z1602 u79 79) u93 93) u96 96),(R u53 Z2821 53),Z4510⟩,⟨⟨(R u68 Z377 68),(R (R Z7433 u16 16) u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1965,(R u57 Z3010 57),(R (R Z5328 u90 90) u93 93)⟩,⟨(R (R (R u15 Z728 15) u16 16) u31 31),Z2242,Z3424,(R (R Z5564 u93 93) u126 126)⟩,⟨Z1130,Z2659,Z3837,(R Z6098 u64 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7021 u64 64),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1760 u106 106),Z2891,Z4708⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z7511 u64 64),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u103 Z2020 103),(R Z3075 u64 64),(R (R Z5409 u90 90) u124 124)⟩,⟨Z930,Z2321,Z3585,(R Z5695 u124 124)⟩,⟨(R u32 Z1200 32),Z2704,Z3878,(R (R Z6314 u16 16) u31 31)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7193 u16 16) u31 31),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u4 Z1828 4),(R u57 Z2921 57),Z5217⟩,⟨⟨(R u4 Z561 4),(R Z7681 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u103 Z2066 103),(R (R Z3235 u31 31) u64 64),(R Z5451 u124 124)⟩,⟨(R u4 Z978 4),(R u48 (R u15 Z2408 15) 48),Z3690,(R (R Z5814 u124 124) u126 126)⟩,⟨(R Z1364 u31 31),(R u53 Z2736 53),Z4238,(R Z6478 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6686 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),(R u117 Z2780 117),Z4339⟩,⟨⟨(R u4 Z335 4),(R (R Z7298 u16 16) u31 31),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u117 Z1905 117),(R u57 Z2950 57),(R (R Z5310 u124 124) u126 126)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z7831 u64 64),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,Z2212,Z3355,(R Z5523 u93 93)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u121 (R u117 Z2550 117) 121),Z3780,(R Z5867 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6917 u16 16),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R u117 Z2836 117),Z4608⟩,⟨⟨(R u1 Z389 1),(R (R (R Z7457 u16 16) u31 31) u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1973,(R u57 Z3015 57),(R Z5355 u90 90)⟩,⟨(R u65 Z840 65),(R u48 (R u42 Z2254 42) 48),Z3488,(R (R Z5581 u93 93) u124 124)⟩,⟨Z1157,Z2665,Z3859,(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7031 u46 46),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1773,Z2904,Z4720⟩,⟨⟨Z517,(R Z7587 u64 64),Z517,Z517⟩,(R u103 Z2026 103),(R u57 (R u53 Z3123 53) 57),(R (R (R Z5415 u90 90) u124 124) u126 126)⟩,⟨Z942,Z2342,Z3594,(R (R Z5705 u124 124) u126 126)⟩,⟨(R u86 Z1224 86),(R Z2716 u124 124),Z3882,(R Z6329 u16 16)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7215,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u4 Z1836 4),(R u57 Z2929 57),(R Z5223 u93 93)⟩,⟨⟨(R u68 Z580 68),(R Z7726 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u57 (R u42 Z2089 42) 57),Z3259,(R Z5478 u124 124)⟩,⟨(R u4 Z987 4),(R u15 Z2417 15),Z3712,(R Z5832 u124 124)⟩,⟨Z1375,(R u117 Z2740 117),(R Z4248 u126 126),(R (R Z6598 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6712 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u117 (R u86 Z2786 86) 117),(R Z4398 u93 93)⟩,⟨⟨(R u4 Z347 4),(R Z7392 u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u117 (R u103 Z1913 103) 117),(R u57 (R u42 Z2954 42) 57),(R Z5315 u90 90)⟩,⟨⟨(R u78 Z691 78),(R (R Z7839 u46 46) u64 64),(R u78 Z691 78),(R u78 Z691 78)⟩,Z2230,Z3375,(R Z5551 u93 93)⟩,⟨(R u86 Z1103 86),Z2600,Z3823,(R Z5871 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z6937 u16 16) u31 31),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u65 Z1689 65),(R u117 (R u103 Z2846 103) 117),Z4632⟩,⟨⟨(R u65 Z424 65),(R (R Z7475 u16 16) u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u103 Z2007 103),(R u121 Z3039 121),(R Z5382 u90 90)⟩,⟨(R Z885 u22 22),(R (R (R Z2291 u106 106) u112 112) u124 124),Z3498,(R (R Z5585 u93 93) u124 124)⟩,⟨Z1163,Z2671,Z3864,(R Z6230 u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7070 u16 16),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u103 Z1802 103),Z2908,(R Z4730 u126 126)⟩,⟨⟨(R Z541 u79 79),(R Z7622 u64 64),(R Z541 u79 79),(R Z541 u79 79)⟩,Z2030,(R (R Z3180 u30 30) u64 64),(R Z5423 u93 93)⟩,⟨Z961,Z2347,Z3614,(R Z5793 u124 124)⟩,⟨(R u57 Z1248 57),(R u53 Z2722 53),Z3886,(R (R Z6346 u16 16) u64 64)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z7237 u64 64),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u68 Z1851 68),(R u121 Z2933 121),(R (R Z5233 u93 93) u126 126)⟩,⟨⟨(R u68 Z589 68),(R Z7732 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u121 Z2125 121),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R Z5486 u126 126)⟩,⟨(R u68 Z1002 68),(R u103 Z2441 103),Z3719,(R Z5836 u124 124)⟩,⟨Z1389,(R u117 Z2745 117),(R Z4278 u90 90),(R Z6614 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6650 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1398,(R u117 Z2752 117),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z281,(R Z7282 u64 64),Z281,Z281⟩,(R u68 Z1860 68),(R u121 Z2940 121),Z5281⟩,⟨⟨(R u78 Z632 78),(R (R (R Z7793 u31 31) u46 46) u64 64),(R u78 Z632 78),(R u78 Z632 78)⟩,(R (R u42 Z2157 42) u46 46),Z3331,Z5499⟩,⟨(R u68 Z1012 68),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z3756,(R (R Z5860 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z6792 u16 16) u64 64),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1473 u31 31),(R u53 Z2810 53),Z4500⟩,⟨⟨(R u68 Z367 68),(R Z7423 u16 16),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1937,(R u57 Z3001 57),(R (R Z5324 u90 90) u124 124)⟩,⟨⟨(R u15 Z718 15),(R Z7852 u64 64),(R u15 Z718 15),(R u15 Z718 15)⟩,Z2239,Z3415,(R Z5558 u93 93)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z2623,Z3830,(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6970 u64 64),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u42 Z1729 42),(R Z2880 u64 64),Z4692⟩,⟨⟨Z436,(R (R (R Z7485 u16 16) u46 46) u64 64),Z436,Z436⟩,(R u103 Z2013 103),Z3072,(R (R Z5395 u90 90) u126 126)⟩,⟨(R Z914 u90 90),(R Z2318 u46 46),Z3566,(R Z5685 u126 126)⟩,⟨Z1179,Z2693,Z3875,(R Z6298 u16 16)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7184 u46 46),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u4 Z1822 4),(R u57 Z2917 57),(R (R Z5206 u90 90) u126 126)⟩,⟨⟨(R u4 Z554 4),(R Z7642 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z2053 u39 39),(R Z3232 u64 64),Z5446⟩,⟨Z970,(R u48 Z2404 48),Z3642,(R Z5811 u124 124)⟩,⟨(R Z1311 u30 30),(R u53 Z2729 53),Z4208,Z6418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6672 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1413 32),(R u53 Z2758 53),(R Z4310 u90 90)⟩,⟨⟨(R u103 Z317 103),(R (R Z7289 u46 46) u64 64),(R u103 Z317 103),(R u103 Z317 103)⟩,Z1871,(R u121 Z2945 121),Z5291⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z7819 u46 46),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,Z2194,Z3351,(R (R Z5506 u124 124) u126 126)⟩,⟨Z1018,(R u57 (R u53 Z2518 53) 57),Z3762,(R Z5864 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6902 u16 16),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R (R Z1603 u79 79) u93 93) u96 96),(R u117 Z2833 117),Z4512⟩,⟨⟨(R u68 Z378 68),(R Z7436 u16 16),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1966,(R u57 Z3011 57),(R (R (R Z5337 u90 90) u93 93) u124 124)⟩,⟨(R (R (R u15 Z730 15) u16 16) u31 31),(R u48 (R u42 Z2243 42) 48),Z3427,(R Z5565 u93 93)⟩,⟨Z1135,Z2660,Z3841,(R Z6100 u64 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7023 u46 46),(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1762 u106 106),Z2897,(R Z4714 u126 126)⟩,⟨⟨(R u15 Z500 15),(R Z7560 u64 64),(R u15 Z500 15),(R u15 Z500 15)⟩,(R u103 Z2021 103),(R u57 (R u53 Z3110 53) 57),(R (R Z5410 u90 90) u126 126)⟩,⟨Z935,Z2325,Z3589,Z5698⟩,⟨(R u32 Z1202 32),(R Z2713 u124 124),Z3879,(R Z6318 u16 16)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7198 u16 16) u46 46),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u4 Z1831 4),(R u57 Z2922 57),Z5218⟩,⟨⟨(R u4 Z566 4),(R (R Z7684 u46 46) u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z2082 u112 112),(R Z3237 u31 31),Z5473⟩,⟨(R u4 Z980 4),(R u48 (R u15 Z2411 15) 48),Z3691,(R Z5815 u124 124)⟩,⟨(R Z1367 u31 31),(R u117 Z2737 117),Z4240,Z6502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6688 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),(R u117 Z2782 117),Z4354⟩,⟨⟨(R u4 Z340 4),(R (R Z7303 u16 16) u46 46),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u117 Z1907 117),(R u57 Z2951 57),(R Z5311 u124 124)⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z7832 u64 64),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,Z2213,Z3357,(R Z5527 u93 93)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R u121 (R u117 Z2551 117) 121),Z3784,(R Z5868 u126 126)⟩⟩,⟨⟨⟨Z88,(R Z6928 u46 46),Z88,Z88⟩,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R u117 Z2843 117),(R Z4612 u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7460 u16 16) u31 31) u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1974,(R u121 Z3036 121),(R (R Z5360 u90 90) u124 124)⟩,⟨(R u65 Z843 65),(R u48 (R u42 Z2255 42) 48),Z3489,(R (R Z5582 u93 93) u126 126)⟩,⟨Z1158,Z2666,Z3860,(R Z6166 u64 64)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7033 u46 46) u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1779,Z2905,(R (R Z4722 u124 124) u126 126)⟩,⟨⟨Z529,(R (R Z7604 u31 31) u64 64),Z529,Z529⟩,(R u103 Z2027 103),(R u121 (R u117 Z3142 117) 121),(R (R Z5416 u90 90) u124 124)⟩,⟨Z952,Z2344,Z3595,(R Z5706 u124 124)⟩,⟨(R Z1233 u96 96),(R Z2717 u124 124),Z3883,(R Z6330 u16 16)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7225,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u4 Z1837 4),(R u121 Z2930 121),(R Z5226 u93 93)⟩,⟨⟨(R u68 Z581 68),(R Z7727 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u57 Z2095 57),Z3261,Z5482⟩,⟨(R u4 Z989 4),(R u15 Z2420 15),Z3713,(R Z5833 u126 126)⟩,⟨Z1381,(R u117 Z2741 117),Z4250,Z6602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6730 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1469 u30 30) u31 31),(R u117 (R u86 Z2789 86) 117),(R Z4406 u93 93)⟩,⟨⟨(R u4 Z353 4),(R (R Z7394 u46 46) u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u117 Z1914 117),(R u57 (R u42 Z2956 42) 57),(R Z5318 u90 90)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z7845 u46 46) u64 64),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,Z2235,Z3376,(R Z5554 u93 93)⟩,⟨(R u86 Z1105 86),Z2602,Z3826,(R (R Z5872 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6942 u16 16) u46 46),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u65 Z1694 65),(R u117 Z2847 117),Z4636⟩,⟨⟨(R u65 Z427 65),(R (R Z7478 u16 16) u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u103 Z2008 103),(R u121 Z3040 121),(R (R Z5387 u90 90) u124 124)⟩,⟨(R Z887 u22 22),(R (R Z2292 u106 106) u124 124),Z3500,(R (R Z5586 u93 93) u126 126)⟩,⟨Z1165,Z2673,Z3866,(R Z6232 u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7071 u16 16),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u103 Z1803 103),Z2909,(R Z4732 u126 126)⟩,⟨⟨(R Z544 u79 79),(R Z7626 u64 64),(R Z544 u79 79),(R Z544 u79 79)⟩,(R u48 Z2041 48),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z5425 u93 93)⟩,⟨Z966,(R u78 Z2383 78),Z3615,(R Z5794 u126 126)⟩,⟨(R u121 Z1276 121),(R u53 Z2724 53),Z3970,(R (R Z6348 u16 16) u64 64)⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R Z7247 u64 64),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,(R u68 Z1853 68),(R u121 Z2936 121),(R Z5234 u93 93)⟩,⟨⟨(R u68 Z590 68),(R (R Z7781 u31 31) u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u121 Z2126 121),(R (R (R Z3314 u96 96) u112 112) u126 126),Z5495⟩,⟨(R u68 Z1004 68),(R u103 Z2444 103),Z3733,(R Z5837 u126 126)⟩,⟨Z1390,(R u117 Z2747 117),(R Z4282 u90 90),Z6618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15044 ok15044)
