import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33929 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 783720902088310828) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 9297969747952281223198) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 8486466146488078221370) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566565) (lf 1044923084413141012) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624270987) (lf 139647037456438) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 810742496027377708) (lf 131404458746023) (lf 131404458746023)) (node (lf 972894631594852500) (lf 9372081014206750490710) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178765) (lf 936838893184614436) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 86866519113756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655849) (lf 1026916379263418414) (lf 3825655849) (lf 3825655849)) (node (lf 53332690051153) (lf 124807321944120) (lf 53332690051153) (lf 53332690051153)) (node (lf 3342661) (lf 7231916400593078714404) (lf 3342661) (lf 3342661))) (node (node (lf 105014031999119) (lf 116553870311452) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 9371981916323250487348) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 140750240186380) (lf 1941731) (lf 1941731)) (node (lf 3187075) (lf 936849883871707192) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 837756398552432670) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 1026933971449659468) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17181769944) (lf 972881983049498644) (lf 17181769944) (lf 17181769944))) (node (node (lf 81605370651179753903570950) (lf 116557158711372) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 1144008871808253996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761685926086) (lf 124807321600014) (lf 118761685926086) (lf 118761685926086)) (node (lf 3293463) (lf 972874287273410608) (lf 3293463) (lf 3293463))) (node (node (lf 711652314142883974) (lf 963864884028997660) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819325107) (lf 95663954690094) (lf 12819325107) (lf 12819325107)) (node (lf 64328477483045) (lf 1022435875957178438) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178833) (lf 936852087726800934) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 1035944469373550620) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 139646433067062) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 747685508603494414) (lf 7315693645) (lf 7315693645)) (node (lf 86870344319004) (lf 990906279848018000) (lf 86870344319004) (lf 86870344319004)))) (node (node (node (lf 1171591) (lf 1135002772535476270) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 8486430102297896402974) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 138546787385420) (lf 1728595) (lf 1728595)) (node (lf 141304224653501) (lf 103364831658006) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3288473615) (lf 963886877416013908) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 7896134299634698403884) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368585) (lf 124806919094328) (lf 14564368585) (lf 14564368585)) (node (lf 3440941) (lf 12617777246) (lf 3440941) (lf 3440941))) (node (node (lf 10805780629) (lf 1135002771930857500) (lf 10805780629) (lf 10805780629)) (node (lf 105015844126878) (lf 1135002771931267118) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 140753059471464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408225) (lf 140750106263600) (lf 3408225) (lf 3408225))) (node (node (lf 8412526040113556504708) (lf 1144040757645852700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 125351037239350) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 936852086116188174) (lf 7449927727) (lf 7449927727)) (node (lf 113254932381703) (lf 140752253861980) (lf 113254932381703) (lf 113254932381703)))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 9298194927933650157598) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 1144027563506270286) (lf 51133264076821) (lf 51133264076821)) (node (lf 17181958334) (lf 936853186164686870) (lf 17181958334) (lf 17181958334))) (node (node (lf 1543675923) (lf 138547391594592) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 9298185928430976794668) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995575837) (lf 1044959919126413348) (lf 51132995575837) (lf 51132995575837)) (node (lf 3309881) (lf 972891879459455056) (lf 3309881) (lf 3309881))) (node (node (lf 156136825397260) (lf 117653515976732) (lf 156136825397260) (lf 156136825397260)) (node (lf 14161584323) (lf 954862082686812212) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 1044923083876270092) (lf 15638257865) (lf 15638257865)) (node (lf 3285391) (lf 1153035865627951152) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 6862972508620426952734) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 1135009369000869946) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657385142991847472) (lf 1153042460416114702) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 138547525812252) (lf 8117540284307098763344) (lf 138547525812252) (lf 138547525812252))))) (node (node (node (node (lf 548899) (lf 837764097616855084) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 927828389891850270) (lf 1400875) (lf 1400875)) (node (lf 100949364581849158054887438) (lf 1035930175722487866) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217805837) (lf 954865384510095418) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 810742497369554988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 1135033558256894048) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 828753601639153702) (lf 3326221) (lf 3326221))) (node (node (lf 954846693886673028) (lf 86867861291036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622761) (lf 837765193303277614) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348696) (lf 12752224355) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342663) (lf 7231952429390097743908) (lf 3342663) (lf 3342663))) (node (node (lf 10805821592) (lf 126450682920988) (lf 10805821592) (lf 10805821592)) (node (lf 98531217785703672605851654) (lf 954865381221548086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 936825694615896076) (lf 1958091) (lf 1958091)) (node (lf 3416479) (lf 107764891746372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 116554675683404) (lf 5436465229) (lf 5436465229)) (node (lf 140753059381432) (lf 7674728321559367811092) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 96217938927759) (lf 139646903238732) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318457376912) (lf 837764095133827116) (lf 97318457376912) (lf 97318457376912)) (node (lf 118211594469526) (lf 124807321649172) (lf 118211594469526) (lf 118211594469526)) (node (lf 3522845) (lf 140749300826160) (lf 3522845) (lf 3522845))) (node (node (lf 963857191810515078) (lf 1135001672419213340) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021045) (lf 8486430111093989425198) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598382910851810972958756) (lf 1022435876628267088) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424597) (lf 104464745480230) (lf 3424597) (lf 3424597))) (node (node (lf 88255274378863047984037892) (lf 1026938369496236060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 1026933971449659446) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 104464343220238) (lf 7315497005) (lf 7315497005)) (node (lf 94567060045852) (lf 140751985410136) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 598057) (lf 837768495663366196) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 8412670147600688250910) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916739) (lf 1144052852273938508) (lf 14295916739) (lf 14295916739)) (node (lf 140754468831420) (lf 972865490509299734) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 5436219409) (lf 1035944471454072916) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 7896161321232462676012) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 124807858618438) (lf 1810643) (lf 1810643)) (node (lf 3359023) (lf 114361961283664) (lf 3359023) (lf 3359023))) (node (node (lf 14563942553) (lf 98961147199516) (lf 14563942553) (lf 14563942553)) (node (lf 139650795946142) (lf 9371981913024715604014) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 720658413146783756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 990896383438061616) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 774706000950558750) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 1035953265466703926) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 972881982646845454) (lf 17114718439) (lf 17114718439)) (node (lf 117653515763717) (lf 936856480941473860) (lf 117653515763717) (lf 117653515763717)))) (node (node (node (lf 1646761) (lf 113258623778870) (lf 1646761) (lf 1646761)) (node (lf 11142328842871013457958) (lf 783720896786710572) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762974726248130400632852) (lf 963886874932985940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249059068) (lf 882787996645490710) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013707411) (lf 1144039658604183652) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571348) (lf 6862999539014284247086) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16913244372) (lf 124807321796646) (lf 16913244372) (lf 16913244372)) (node (lf 3473723) (lf 140751448309840) (lf 3473723) (lf 3473723))) (node (node (lf 157232243326990) (lf 138546787041308) (lf 157232243326990) (lf 157232243326990)) (node (lf 1613893) (lf 1144013269854945332) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 7674638245168773726220) (lf 909421) (lf 909421)) (node (lf 3457393) (lf 140750106329144) (lf 3457393) (lf 3457393))) (node (node (lf 7046766631) (lf 783713203023888414) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 927843784262795322) (lf 51132458639373) (lf 51132458639373)) (node (lf 958547) (lf 1153003977911222292) (lf 958547) (lf 958547)) (node (lf 86870344695838) (lf 1153042464845299792) (lf 86870344695838) (lf 86870344695838))))) (node (node (node (node (lf 1597573) (lf 94567060308012) (lf 1597573) (lf 1597573)) (node (lf 3959775267) (lf 1026907583170396190) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 9298185936127558189114) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800631) (lf 8117396136133673811988) (lf 8523800631) (lf 8523800631))) (node (node (lf 95117487743115) (lf 102263641866298) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 94563100704812) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 9372081023002843512934) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 91270203293734) (lf 3260687) (lf 3260687))) (node (node (lf 47832447000599) (lf 1144001175226662940) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414197357163462698) (lf 837765194645454894) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 827491) (lf 127558584074344) (lf 827491) (lf 827491)) (node (lf 3440973) (lf 1153042461892509732) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 963883575726948380) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1035930175722176566) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 1153049057351761932) (lf 1663147) (lf 1663147)) (node (lf 3539325) (lf 12752224350) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155205) (lf 837765192095219719) (lf 1155205) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 86867861667870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6510223377) (lf 1144030862041055308) (lf 6510223377) (lf 6510223377)) (node (lf 2072701) (lf 8117504222524730900500) (lf 2072701) (lf 2072701))) (node (node (lf 113811198828687) (lf 963883579015348302) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959857203) (lf 954857684640301100) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 124807187447830) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 101165807943736) (lf 3178789) (lf 3178789))) (node (node (lf 5972893719) (lf 837765192095219740) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 8412670156396781273134) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 1044959922079203408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 7674674293757002055728) (lf 3424599) (lf 3424599))) (node (node (lf 125905692565667) (lf 125351037239324) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 116554675683382) (lf 5973352521) (lf 5973352521)) (node (lf 138554371768492) (lf 990879888481943566) (lf 138554371768492) (lf 138554371768492)) (node (lf 98965106622492) (lf 140753059151976) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1253511) (lf 927840488210939956) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 963857188119035934) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 963883576398102606) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529118) (lf 140748227002390) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14026940559) (lf 117656804655190) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 963864884700430380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 15235022942) (lf 1810525) (lf 1810525)) (node (lf 3375413) (lf 17181425824) (lf 3375413) (lf 3375413))) (node (node (lf 12550660235) (lf 98962489376796) (lf 12550660235) (lf 12550660235)) (node (lf 2621488) (lf 1144013269854765108) (lf 2621488) (lf 2621488)) (node (lf 1044962122311188646) (lf 792721504743063564) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506533) (lf 8117450194722365145136) (lf 3506533) (lf 3506533))) (node (node (lf 127004935774371) (lf 7822194193255813709854) (lf 127004935774371) (lf 127004935774371)) (node (lf 12175202411205714526218) (lf 1144040757645852726) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718383) (lf 7674728318260832927758) (lf 17114718383) (lf 17114718383)) (node (lf 8926265372) (lf 1153042464039993412) (lf 8926265372) (lf 8926265372)))) (node (node (node (lf 2885804043) (lf 117656804573238) (lf 2885804043) (lf 2885804043)) (node (lf 97318524510351) (lf 7822203208151649861676) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311307530389) (lf 1135023662652194900) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 936831192174034966) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 1144040758115811430) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 810743596881182766) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825498701903) (lf 124807187660848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375425) (lf 120957017243740) (lf 3375425) (lf 3375425))) (node (node (lf 10805829783) (lf 954865381221548060) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 954862083492184116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 104466222252044) (lf 892971) (lf 892971)) (node (lf 3359091) (lf 104465953439800) (lf 3359091) (lf 3359091))) (node (node (lf 7046832169) (lf 6862999530218191224862) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 9371873833230728282170) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974899) (lf 828750302298963988) (lf 974899) (lf 974899)) (node (lf 86870344859678) (lf 1153049062720471132) (lf 86870344859678) (lf 86870344859678))))) (node (node (node (node (lf 1597575) (lf 963864887183458348) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 837756397210255390) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416656582) (lf 9372080998813587701818) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17248887001) (lf 103364025892884) (lf 17248887001) (lf 17248887001))) (node (node (lf 94567664820356) (lf 1135009369739460666) (lf 94567664820356) (lf 94567664820356)) (node (lf 401449) (lf 94564442882092) (lf 401449) (lf 401449)) (node (lf 103367511432038939215151126) (lf 1022418279878557708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 103365905481776) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546404981246148614) (lf 837764092583575580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414197357163462698) (lf 9371783754641110941742) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1892579) (lf 127558584090728) (lf 1892579) (lf 1892579)) (node (lf 3408207) (lf 7674638259462424887334) (lf 3408207) (lf 3408207))) (node (node (lf 11476983971) (lf 1135020364117164060) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 117653516156982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1024109) (lf 7305586271203111387150) (lf 1024109) (lf 1024109)) (node (lf 3441023) (lf 140750643232836) (lf 3441023) (lf 3441023)))) (node (node (node (lf 122887) (lf 963865986695086126) (lf 122887) (lf 122887)) (node (lf 103915728511147) (lf 7822347315643144585246) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912791167120) (lf 1135024762163740748) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436586065690716) (lf 1153049057888632852) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 7600842271574581174406) (lf 1135020364721520718) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148170915) (lf 1035922479140929580) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 124804636852246) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 107764757299268) (lf 3227943) (lf 3227943))) (node (node (lf 10268893333) (lf 963865983540641820) (lf 10268893333) (lf 10268893333)) (node (lf 105015911243935) (lf 963865984212058158) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062975421309026468) (lf 1044959922616074328) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277145) (lf 936852088397889584) (lf 3277145) (lf 3277145))) (node (node (lf 125906229502117) (lf 1035953265466703900) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 1026938369496236086) (lf 14027399367) (lf 14027399367)) (node (lf 909391) (lf 7305658328797149446158) (lf 909391) (lf 909391)) (node (lf 102263641554972) (lf 140751448555600) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1253509) (lf 98964972765236) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1134993975838244894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995625029) (lf 9371909873022863589454) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529118) (lf 104466222333974) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879587985) (lf 1144031962157006934) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1035922479141093420) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057741) (lf 1022418281489170468) (lf 68725987057741) (lf 68725987057741)) (node (lf 3424567) (lf 140750643003460) (lf 3424567) (lf 3424567))) (node (node (lf 1532043) (lf 102258474139676) (lf 1532043) (lf 1532043)) (node (lf 4765294659) (lf 837768493180338228) (lf 4765294659) (lf 4765294659)) (node (lf 7047274569) (lf 882793497290637324) (lf 7047274569) (lf 7047274569)) (node (lf 3457383) (lf 7969930285327948841008) (lf 3457383) (lf 3457383))) (node (node (lf 8486285992611741450374) (lf 9297933719155262193694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 963872580610654266) (lf 1663171) (lf 1663171)) (node (lf 1657385143260479568) (lf 1153035863346249742) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 125353386082332) (lf 1153035867104346182) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 11476770955) (lf 126452763508790) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 8486285994806401679404) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307415701) (lf 1026938369496318038) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 747687708834709540) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 783713199668314140) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 927837185984872494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641437727) (lf 1044959919931719728) (lf 52232641437727) (lf 52232641437727)) (node (lf 3506497) (lf 17181179998) (lf 3506497) (lf 3506497))) (node (node (lf 105014166282383) (lf 1035930175722176540) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026930679425286276) (lf 1035926877187604532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 140750105968652) (lf 811051) (lf 811051)) (node (lf 3506547) (lf 7969876246530466807864) (lf 3506547) (lf 3506547))) (node (node (lf 12416524455) (lf 7896017198347805163550) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784587) (lf 8486457139288823463994) (lf 52232238784587) (lf 52232238784587)) (node (lf 1859795) (lf 936836693356052500) (lf 1859795) (lf 1859795)) (lf 1134993976442454046))))) (node (node (node (node (node (lf 286731) (lf 783720902222528556) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 9371756724247253647390) (lf 12416589993) (lf 12416589993)) (node (lf 52232104534031) (lf 9298122885732774887482) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389566549) (lf 140748226986004) (lf 8389566549) (lf 8389566549))) (node (node (lf 1400971) (lf 102263507484730) (lf 1400971) (lf 1400971)) (node (lf 7010555477762724118670) (lf 7600869300864496861228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990909030104334484) (lf 1035953265466703968) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195149) (lf 990882088713158692) (lf 3195149) (lf 3195149))) (node (node (lf 83418980732527781374738436) (lf 927828389891653660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 1035923578652377134) (lf 3825655833) (lf 3825655833)) (node (lf 53332690018385) (lf 1022424879901212728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 7674638258362913259556) (lf 3162439) (lf 3162439))) (node (node (lf 855771900802154638) (lf 117653516156956) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834058006599) (lf 9372080995515052818484) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941707) (lf 8117450174931155845132) (lf 1941707) (lf 1941707)) (node (lf 3219847) (lf 8117540271112959230008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 1035922481221517356) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 8412553054010376405022) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 1135020364117164108) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17181769912) (lf 104463537520660) (lf 17181769912) (lf 17181769912))) (node (node (lf 81605370723237347941498886) (lf 9060483148) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318457409704) (lf 837764093791649836) (lf 97318457409704) (lf 97318457409704)) (node (lf 118761685926038) (lf 140752723230734) (lf 118761685926038) (lf 118761685926038)) (node (lf 3326231) (lf 990888685782925360) (lf 3326231) (lf 3326231))) (node (node (lf 7895918115861830975622) (lf 94564442800156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325099) (lf 1144009971320061998) (lf 12819325099) (lf 12819325099)) (node (lf 57731139018789) (lf 124807858077766) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 140750106181670) (lf 3244369) (lf 3244369))) (node (node (lf 55528894308389) (lf 1135023662652096540) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 954876376337989686) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 792721504877281294) (lf 7315693613) (lf 7315693613)) (node (lf 86870478536732) (lf 114361826525264) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1237127) (lf 1144009971790233646) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 9298086841542593069086) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 139646433230924) (lf 5839167571) (lf 5839167571)) (node (lf 141304224522429) (lf 104464343285782) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5435957263) (lf 116557158809684) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 927836087681400876) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 15235252384) (lf 14564368537) (lf 14564368537)) (node (lf 3457325) (lf 127555966599272) (lf 3457325) (lf 3457325))) (node (node (lf 12416393365) (lf 1144009971319816220) (lf 12416393365) (lf 12416393365)) (node (lf 139650796044462) (lf 1144009971320225838) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 720654015100207116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440993) (lf 882809992380973104) (lf 3440993) (lf 3440993))) (node (node (lf 8412526040113757855876) (lf 1144052852273938460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 126450683084854) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 103363623239694) (lf 8523735119) (lf 8523735119)) (node (lf 113258757996572) (lf 17181425758) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 1646737) (lf 1144013270459334708) (lf 1646737) (lf 1646737)) (node (lf 26941189349391) (lf 9371981904228622581790) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972254741) (lf 9371972923417646891086) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754603065534) (lf 972881983183716374) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 5570224147) (lf 139646903238752) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447573) (lf 9371972904725949218860) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556701) (lf 140752723410980) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359035) (lf 990906277968969808) (lf 3359035) (lf 3359035))) (node (node (lf 1279072873654419468) (lf 6442893340) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13624729795) (lf 963869282075770932) (lf 13624729795) (lf 13624729795)) (node (lf 15638257833) (lf 140748226920460) (lf 15638257833) (lf 15638257833)) (node (lf 3375473) (lf 1153042462697816112) (lf 3375473) (lf 3375473))) (node (node (lf 2751782949) (lf 783713201681711134) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 1144016568389828666) (lf 51132727140421) (lf 51132727140421)) (node (lf 1657384043480219696) (lf 140747018584078) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 139646903238684) (lf 972891875030270032) (lf 139646903238684) (lf 139646903238684))))) (node (node (node (node (lf 1138821) (lf 94563100622853) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 954849988058726430) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 1135009369001033786) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852433461) (lf 1153018271562596372) (lf 7852433461) (lf 7852433461))) (node (node (lf 80999653353768227677749252) (lf 963872580610506757) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 8412526040109193527340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65427317923927) (lf 1144040757645852768) (lf 65427317923927) (lf 65427317923927)) (node (lf 3162383) (lf 103365234393126) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 1026907583170199580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622745) (lf 7600896323561772761134) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457348688) (lf 15235268796) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195211) (lf 104466222448676) (lf 3195211) (lf 3195211))) (node (node (lf 10805821584) (lf 138546787221532) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821735768226848774) (lf 963872580610506806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 1153035863212032012) (lf 1958059) (lf 1958059)) (node (lf 3441021) (lf 114361961513040) (lf 3441021) (lf 3441021)))) (node (node (node (lf 172037) (lf 95666437537838) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 927828389892030494) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 1026937269984591948) (lf 6510223439) (lf 6510223439)) (node (lf 1024123) (lf 8117450179329202356244) (lf 1024123) (lf 1024123))) (node (node (lf 113810124972175) (lf 139647037456460) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318323159184) (lf 8412553061706957799468) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777753) (lf 1044959918052671508) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 103366442352696) (lf 3359007) (lf 3359007))) (node (node (lf 1253401) (lf 1144008871808172060) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 9298086850338686091310) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 972891876976427088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 140750240399398) (lf 3473749) (lf 3473749))) (node (node (lf 88255274414891845003001860) (lf 1035945568885194780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 1035941170838618166) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 882793497424855054) (lf 16980484325) (lf 16980484325)) (node (lf 95666437472284) (lf 140752253845596) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 79791760605869320014184452) (lf 98961147199493) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 8486457123895660675102) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 7896161339924160348238) (lf 14295916691) (lf 14295916691)) (node (lf 140754468700348) (lf 990879889018814486) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 9731956877) (lf 1135023663256404052) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 954857685445673004) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 124808529707088) (lf 1810635) (lf 1810635)) (node (lf 3408175) (lf 118760007794776) (lf 3408175) (lf 3408175))) (node (node (lf 14564139161) (lf 927840484519739420) (lf 14564139161) (lf 14564139161)) (node (lf 21475295280) (lf 9372080992216517935150) (lf 21475295280) (lf 21475295280)) (node (lf 131407143297191) (lf 675616916227932172) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 104465416568880) (lf 3391845) (lf 3391845))) (node (node (lf 88858040197222780681601030) (lf 6862963501421172195358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1135032458745249846) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 104463134867470) (lf 16040911055) (lf 16040911055)) (node (lf 117656670355484) (lf 1153035866970128452) (lf 117656670355484) (lf 117656670355484)))) (node (node (node (lf 7379454317793767374980) (lf 113258757996598) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328842871013457934) (lf 6862972516317008347180) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102762974726246480931749908) (lf 8486466160781729382484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3416479) (lf 891795195900248086) (lf 3416479) (lf 3416479))) (node (node (lf 14161191059) (lf 1144039658134208519) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 810743595539005486) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690001999) (lf 140752723427366) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506491) (lf 990910676015480920) (lf 3506491) (lf 3506491))) (node (node (lf 157236471259158) (lf 139646432886812) (lf 157236471259158) (lf 157236471259158)) (node (lf 55530505183301) (lf 7896134304032744914996) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 8117360102938608271372) (lf 893027) (lf 893027)) (node (lf 3482023) (lf 882809992917844024) (lf 3482023) (lf 3482023))) (node (node (lf 3825541157) (lf 9297942726354516951070) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 8412643141396086767674) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958515) (lf 738678309751390228) (lf 958515) (lf 958515)) (node (lf 927828393717252126) (lf 140751447769168) (lf 927828393717252126) (lf 927828393717252126))))) (node (node (node (node (lf 1138823) (lf 927836090164428844) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 1035914782559354910) (lf 3959775243) (lf 3959775243)) (node (lf 131405666967751) (lf 9371972912422530613306) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986798679) (lf 8560117993903508357140) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 1026922978548154426) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719405) (lf 927836086473244716) (lf 3288719405) (lf 3288719405)) (node (lf 52232641372183) (lf 124805308317708) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 1044926383753330726) (lf 3195157) (lf 3195157))) (node (node (lf 47832447049751) (lf 783720896249823260) (lf 47832447049751) (lf 47832447049751)) (node (lf 172631513325618) (lf 8412553062806469427246) (lf 172631513325618) (lf 172631513325618)) (node (lf 843875) (lf 17181728956) (lf 843875) (lf 843875)) (node (lf 3457357) (lf 6789194543922755797030) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 113256140750876) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1135009369000722486) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986468854513834) (lf 720657313769357326) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3359103) (lf 127556101046376) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1220741) (lf 95666437718062) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292748) (lf 1035914782559535134) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553310987325458780586000) (lf 117654187327564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14020088513050675347548) (lf 1153035863748902932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6420178585566483398790) (lf 113258623926350) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 963864884029259820) (lf 3959873587) (lf 3959873587)) (node (lf 103971162662587912732344344) (lf 124807321665558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195173) (lf 1044936279357980728) (lf 3195173) (lf 3195173))) (node (node (lf 3825410069) (lf 95662612267036) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198956) (lf 8486457132691753697326) (lf 138551150198956) (lf 138551150198956)) (node (lf 1062977070778040516) (lf 140752723771472) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178841) (lf 8560118009296671146032) (lf 3178841) (lf 3178841))) (node (node (lf 125906229436579) (lf 126450683084828) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 1135023662652096566) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 87970460450830) (lf 1957999) (lf 1957999)) (node (lf 8925921308) (lf 108864402604102) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 1384583) (lf 927840488345157684) (lf 1384583) (lf 1384583)) (node (lf 130304812884109) (lf 9298122870339612098590) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728707) (lf 8412679181188222074958) (lf 1728707) (lf 1728707)) (node (lf 1720444884832141422) (lf 855780696290361366) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805715085) (lf 1035945571099918422) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 8412679162496524402732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332555767885) (lf 127558583844968) (lf 53332555767885) (lf 53332555767885)) (node (lf 3424565) (lf 936856485370658884) (lf 3424565) (lf 3424565))) (node (node (lf 1302667) (lf 1035926877187244060) (lf 1302667) (lf 1302667)) (node (lf 21475295280) (lf 837768491838160948) (lf 21475295280) (lf 21475295280)) (node (lf 1071983720075411622) (lf 828750301762093068) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 8560172052492199690288) (lf 3359079) (lf 3359079))) (node (node (lf 127005338443943) (lf 7895981169550786134046) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 1144052852273938486) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 882783598598979598) (lf 16040714415) (lf 16040714415)) (node (lf 6442680327) (lf 7969930297422576746566) (lf 6442680327) (lf 6442680327)))) (node (node (node (lf 5033287691) (lf 8926265398) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155303) (lf 7895990184446622285868) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510330785941) (lf 1144030862041153620) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 990874387702579222) (lf 3383707) (lf 3383707))) (node (node (lf 1466515) (lf 1144040758250029158) (lf 1466515) (lf 1466515)) (node (lf 31339772698647) (lf 9371756733043346669614) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332689936415) (lf 124807321878576) (lf 53332689936415) (lf 53332689936415)) (node (lf 3408193) (lf 1044956070567280732) (lf 3408193) (lf 3408193))) (node (node (lf 10805829775) (lf 963872580610506780) (lf 10805829775) (lf 10805829775)) (node (lf 97926681115943860034904068) (lf 9371900851529957670964) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 882808890453426188) (lf 909411) (lf 909411)) (node (lf 3391859) (lf 1044939579503476792) (lf 3391859) (lf 3391859))) (node (node (lf 7046897705) (lf 810734799445983262) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 7896161328929044070458) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 103364831641620) (lf 811059) (lf 811059)) (lf 86870479077406)))) (node (node (node (node (lf 1204363) (lf 963864887317676076) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 7600896314765679738910) (lf 11611234443) (lf 11611234443)) (node (lf 936862535504150670) (lf 954876376337989708) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17248886969) (lf 140750106034196) (lf 17248886969) (lf 17248886969))) (node (node (lf 1171471) (lf 1144016568860000314) (lf 1171471) (lf 1171471)) (node (lf 401425) (lf 1026915279751790636) (lf 401425) (lf 401425)) (node (lf 119311441748167) (lf 1022435872064864268) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 104465417109552) (lf 3211543) (lf 3211543))) (node (node (lf 118207768879251) (lf 94563100622876) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559987) (lf 927837185985052718) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779)) (node (lf 3440975) (lf 8560081975002093977638) (lf 3440975) (lf 3440975))) (node (node (lf 12013854883) (lf 1144027563506122780) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 6443073590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893005) (lf 8117243010447808053262) (lf 893005) (lf 893005)) (node (lf 3473791) (lf 936857586761334854) (lf 3473791) (lf 3473791)))) (node (node (node (lf 188423) (lf 963865986829303854) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 7896134291938117009438) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027440272) (lf 1144031961552699468) (lf 14027440272) (lf 14027440272)) (node (lf 14020088513050675347548) (lf 738678309885607958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7600842271574514024582) (lf 1135020364855738446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12148170899) (lf 1135001672419475500) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 124805576917028) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 114361827065936) (lf 3260711) (lf 3260711))) (node (node (lf 10805780631) (lf 95663954444316) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866543) (lf 9298122879135705120814) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 1044956066809143388) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 972880885416919088) (lf 3342681) (lf 3342681))) (node (node (lf 6641602578041397330052) (lf 1135032458745249820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 1035945568885194806) (lf 14564270279) (lf 14564270279)) (node (lf 909359) (lf 1153012773601722382) (lf 909359) (lf 909359)) (node (lf 8926101532) (lf 118760007254104) (lf 8926101532) (lf 8926101532)))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 1144001175227203614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132995624981) (lf 1026933971449806926) (lf 51132995624981) (lf 51132995624981)) (node (lf 141304358887615) (lf 936852086653059094) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14027071633) (lf 125353386082400) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 1135001672419639340) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332555702301) (lf 124807187562532) (lf 53332555702301) (lf 53332555702301)) (node (lf 3473719) (lf 936857584882286662) (lf 3473719) (lf 3473719))) (node (node (lf 102265185779850) (lf 5100716060) (lf 102265185779850) (lf 102265185779850)) (node (lf 5570601027) (lf 8486340042399976734772) (lf 5570601027) (lf 5570601027)) (node (lf 7047258185) (lf 936836692819181580) (lf 7047258185) (lf 7047258185)) (node (lf 3359083) (lf 8117504237917893689392) (lf 3359083) (lf 3359083))) (node (node (lf 1035920284480454790) (lf 9371720695450234617886) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663115) (lf 102261024456762) (lf 1663115) (lf 1663115)) (node (lf 1657385143260479536) (lf 972855591146553358) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 126452763508764) (lf 972886377472131142) (lf 126452763508764) (lf 126452763508764)))) (node (node (node (lf 13624254603) (lf 126452897726518) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 9297942734051098345516) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330671253) (lf 1035945568885276758) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 792723705108496420) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 810734797835190300) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 954858784151748654) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 140749300326448) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522881) (lf 140753058922600) (lf 3522881) (lf 3522881))) (node (node (lf 10671546511) (lf 1135009369000722460) (lf 10671546511) (lf 10671546511)) (node (lf 8412670170696942895236) (lf 1135006070466150452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 614443) (lf 936853185493598220) (lf 614443) (lf 614443)) (node (lf 3539315) (lf 8117450199120411656248) (lf 3539315) (lf 3539315))) (node (node (lf 15637749927) (lf 810734800788160542) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 9371900854828492554298) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859763) (lf 972865490375082004) (lf 1859763) (lf 1859763)) (lf 1134993975837704199))))) (node (node (node (node (node (lf 548875) (lf 810742499852582956) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 837756396002263070) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 9371909862027747311674) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 1663115) (lf 102263641702458) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 7822230229749414133804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1135032458745249888) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 1044925284241702948) (lf 3244301) (lf 3244301))) (node (node (lf 83418980840614172431630340) (lf 954849988058529820) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 1135002771930923054) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 1022431476971077688) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211591) (lf 8117360116132747804708) (lf 3211591) (lf 3211591))) (node (node (lf 88521290481808) (lf 6443073564) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 102259682132022) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 882782499087351820) (lf 1941675) (lf 1941675)) (node (lf 3375485) (lf 8560280143281303289912) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597603) (lf 1135001673023848492) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 8486340030305348829214) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1144027563506122828) (lf 1712209) (lf 1712209)) (node (lf 17181638840) (lf 1044939577087557652) (lf 17181638840) (lf 17181638840))) (node (node (lf 81605370723245044590043142) (lf 138547391594572) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 797232803100295312) (lf 7822257251347178405932) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972895731106496662) (lf 124805308383252) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3391773) (lf 96767761432624) (lf 3391773) (lf 3391773))) (node (node (lf 963853893275631750) (lf 1026915279751708700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295844221098) (lf 7896134300734210031662) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280644) (lf 140752723689542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375445) (lf 936853187238428710) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 1144030862041055260) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 963883575726948406) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 828750301896310798) (lf 8389501005) (lf 8389501005)) (node (lf 94560953008133) (lf 1044949475376562256) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 1368199) (lf 1144009971924451374) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 9371873817837565493278) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 1135032458745249868) (lf 14430150867) (lf 14430150867)) (node (lf 139104127525053) (lf 891800697216483350) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3288473613) (lf 116557293027412) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 8412643133699505373228) (lf 31339638579237) (lf 31339638579237)) (node (lf 977398781112287384) (lf 15235268768) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3506477) (lf 17181409440) (lf 3506477) (lf 3506477))) (node (node (lf 14563877013) (lf 98959670804508) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044446) (lf 9298185929530488422446) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777095) (lf 6051198665889813790732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473761) (lf 936853187909517360) (lf 3473761) (lf 3473761))) (node (node (lf 1368103) (lf 6420241643651337650206) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 138546787385398) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 140750105985038) (lf 8523735087) (lf 8523735087)) (node (lf 116557158711324) (lf 7674737355146901635140) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 1384601) (lf 102263507337270) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 9372080983420424912926) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 9298194954321929224270) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114710206) (lf 104463671738390) (lf 17114710206) (lf 17114710206))) (node (node (lf 10134659219) (lf 139647037456480) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 9371981911925203976236) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718491165) (lf 1022413883576811558) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391803) (lf 114359947477072) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 125351036895260) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 98962489573428) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 846773496364531724) (lf 15638241481) (lf 15638241481)) (node (lf 3408241) (lf 104466222612536) (lf 3408241) (lf 3408241))) (node (node (lf 3288670247) (lf 7600842271570151194654) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7822347331036307374138) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 720658413683654676) (lf 974965) (lf 974965)) (node (lf 139647037456412) (lf 1153040265822011472) (lf 139647037456412) (lf 139647037456412))))) (node (node (node (node (lf 1204357) (lf 94566926090284) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 963857187447685150) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 1144016568389992506) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523800679) (lf 7231952420594004721684) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 963872580610506759) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 9371756731943835041836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775720983) (lf 1144052852273938528) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 104464746020902) (lf 3211535) (lf 3211535))) (node (node (lf 954862087250813060) (lf 1035914782559158300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716906541208) (lf 7822257252446690033710) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401457315920) (lf 114361826566224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375437) (lf 936852087592583204) (lf 3375437) (lf 3375437))) (node (node (lf 88521290481808) (lf 139646433067036) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393167559) (lf 102261024309302) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859787) (lf 990868890144440332) (lf 1859787) (lf 1859787)) (node (lf 3473789) (lf 118760008024152) (lf 3473789) (lf 3473789)))) (node (node (node (lf 303109) (lf 837765192095219717) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 954849988058906654) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 1035944469373550668) (lf 6510223437) (lf 6510223437)) (node (lf 1040507) (lf 8560172037099036901396) (lf 1040507) (lf 1040507))) (node (node (lf 113810124955787) (lf 954876379626373198) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 8486340038001930223660) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 124805308399638) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408159) (lf 104465953980472) (lf 3408159) (lf 3408159))) (node (node (lf 1677910037) (lf 810743593928343580) (lf 1677910037) (lf 1677910037)) (node (lf 139100905971885) (lf 7896161322331974303790) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132933) (lf 114355853836368) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490133) (lf 936839988267057190) (lf 3490133) (lf 3490133))) (node (node (lf 88255274414894044227608580) (lf 1135024762163740700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286981) (lf 1135020364117164086) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 936836692953399310) (lf 15906676909) (lf 15906676909)) (node (lf 95666571690012) (lf 127555966140510) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1106053) (lf 98964972601396) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 9298113863140357341214) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761491) (lf 954876377143345230) (lf 1761491) (lf 1761491)) (node (lf 139104060407996) (lf 87970997321750) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10805715087) (lf 1144030862511161428) (lf 10805715087) (lf 10805715087)) (node (lf 11363446580124630417428) (lf 8412670155297269645356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728715) (lf 124809066578008) (lf 1728715) (lf 1728715)) (node (lf 3440943) (lf 120959031050332) (lf 3440943) (lf 3440943))) (node (node (lf 12550660243) (lf 954862082686615580) (lf 12550660243) (lf 12550660243)) (node (lf 21475295280) (lf 98962489393204) (lf 21475295280) (lf 21475295280)) (node (lf 1071984270166999238) (lf 738678309214519308) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3424613) (lf 140750240481328) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 774706002426953758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 1144039658134208566) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 140750240202766) (lf 16040911023) (lf 16040911023)) (node (lf 117653515763719) (lf 972885277960503364) (lf 117653515763719) (lf 117653515763719)))) (node (node (node (lf 1138699) (lf 116557158711350) (lf 1138699) (lf 1138699)) (node (lf 11142328842871013425166) (lf 783720898263105580) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510599237843) (lf 1026937269984690260) (lf 121510599237843) (lf 121510599237843)) (node (lf 3449251) (lf 7969930271034297679894) (lf 3449251) (lf 3449251))) (node (node (lf 1237139) (lf 1144039658738401380) (lf 1237139) (lf 1237139)) (node (lf 846776247694688404) (lf 7822230230848925761582) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825498701911) (lf 1022418282294476848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 118757993988184) (lf 3522875) (lf 3522875))) (node (node (lf 157236471259150) (lf 102259682131996) (lf 157236471259150) (lf 157236471259150)) (node (lf 55531042086981) (lf 927840485727911988) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007725) (lf 1153018271025725452) (lf 1007725) (lf 1007725)) (node (lf 3506545) (lf 936853188446388280) (lf 3506545) (lf 3506545))) (node (node (lf 7046766629) (lf 9371729702649489375262) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 8486430117691059191866) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974947) (lf 747685509006147604) (lf 974947) (lf 974947)) (node (lf 954849991347306526) (lf 1153042465382170712) (lf 954849991347306526) (lf 954849991347306526))))) (node (node (node (node (lf 1204359) (lf 927836090298646572) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1134993975837900830) (lf 11745468587) (lf 11745468587)) (node (lf 114912858267791) (lf 9298194943326812946490) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798647) (lf 104466222317588) (lf 7986798647) (lf 7986798647))) (node (node (lf 79174300680324) (lf 1035930177802911802) (lf 79174300680324) (lf 79174300680324)) (node (lf 401455) (lf 954857684640120876) (lf 401455) (lf 401455)) (node (lf 65426780905495) (lf 792710506875322380) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 140748629737510) (lf 3227925) (lf 3227925))) (node (node (lf 84022336846697872777953286) (lf 810742494416699420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 172631513325610) (lf 8486340039101441851438) (lf 172631513325610) (lf 172631513325610)) (node (lf 811043) (lf 124807724646468) (lf 811043) (lf 811043)) (node (lf 3490125) (lf 846773498109362214) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 1026933971449659420) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 113254932774966) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 720658413281001486) (lf 1941613) (lf 1941613)) (node (lf 3383707) (lf 17181425852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 927837189810274350) (lf 1351813) (lf 1351813)) (node (lf 11068532857727317475340) (lf 1134993975838081054) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027440328) (lf 1026938369496236108) (lf 14027440328) (lf 14027440328)) (node (lf 1711436586065756268) (lf 8560280123490093989908) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7600770206283894702214) (lf 113258758144078) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3691405347) (lf 94564443062316) (lf 3691405347) (lf 3691405347)) (node (lf 12691760790363645214744) (lf 1022425977131155478) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309861) (lf 140749837697080) (lf 3309861) (lf 3309861))) (node (node (lf 5972893717) (lf 927837185984806940) (lf 5972893717) (lf 5972893717)) (node (lf 1135011022429913260) (lf 9298113871936450363438) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1062977070778040484) (lf 990910671921840216) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211609) (lf 104466222546992) (lf 3211609) (lf 3211609))) (node (node (lf 99517413531813) (lf 138546787385372) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 1144030862041055286) (lf 7047159881) (lf 7047159881)) (node (lf 909415) (lf 1044923084010487822) (lf 909415) (lf 909415)) (node (lf 9060139036) (lf 114361960742992) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1646727) (lf 954862085975212084) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 9371909846634584522782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 8486466157483194499150) (lf 1728659) (lf 1728659)) (node (lf 1720444884832141406) (lf 7674638250666331865110) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 11879456909) (lf 1135024762768031830) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 9371909854331165917228) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725987057749) (lf 17181728928) (lf 68725987057749) (lf 68725987057749)) (node (lf 3473717) (lf 990899680899203140) (lf 3473717) (lf 3473717))) (node (node (lf 1532063) (lf 1135006070465789980) (lf 1532063) (lf 1532063)) (node (lf 21475295280) (lf 7600896326860307644468) (lf 21475295280) (lf 21475295280)) (node (lf 1908841) (lf 103364831576076) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 1153029268558086192) (lf 3408231) (lf 3408231))) (node (node (lf 127005338427555) (lf 774706003769131038) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695947) (lf 927843783054819386) (lf 1695947) (lf 1695947)) (node (lf 7449944145) (lf 1153030365788028942) (lf 7449944145) (lf 7449944145)) (node (lf 9060483100) (lf 8117504250012521594950) (lf 9060483100) (lf 9060483100)))) (node (node (node (lf 9597722763) (lf 9060483126) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 783720899605282860) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510599237829) (lf 9371972926716181774420) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 1153042460952985622) (lf 3178761) (lf 3178761))) (node (node (lf 1728659) (lf 1144052852743716988) (lf 1728659) (lf 1728659)) (node (lf 11437512781245968695334) (lf 837765192095285294) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 69825498701855) (lf 1022424879364341808) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440961) (lf 140752253616220) (lf 3440961) (lf 3440961))) (node (node (lf 12819112095) (lf 102261024309276) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 963869282746941492) (lf 125908377182403) (lf 125908377182403)) (node (lf 909387) (lf 936852085981970444) (lf 909387) (lf 909387)) (node (lf 3424627) (lf 140750240546872) (lf 3424627) (lf 3424627))) (node (node (lf 11342766245) (lf 7600869293167915466782) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 954865382027067450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 104464343269396) (lf 679987) (lf 679987)) (lf 1035914784774340638)))) (node (node (node (node (lf 1335435) (lf 94566926254124) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 7822257243650597011486) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 963883575726948428) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248755897) (lf 882809990501924884) (lf 17248755897) (lf 17248755897))) (node (node (lf 43433863667727) (lf 1144016568994218042) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526761) (lf 1035922479140749356) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 140752723214348) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 882802294725836848) (lf 3227927) (lf 3227927))) (node (node (lf 118208171548823) (lf 927836086473162780) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819341499) (lf 954858784151928878) (lf 12819341499) (lf 12819341499)) (node (lf 1859747) (lf 140752723673156) (lf 1859747) (lf 1859747)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359))) (node (node (lf 12013887651) (lf 963886874261880860) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 125351037075510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892973) (lf 675618015739559950) (lf 892973) (lf 892973)) (node (lf 3506559) (lf 140750777450566) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 1026916381478387758) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 927828391100006430) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791167120) (lf 125351037239372) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436585663037532) (lf 792721505414152214) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1187857) (lf 1144027563976278094) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1144008871808434220) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 124805711134758) (lf 14564384969) (lf 14564384969)) (node (lf 3375405) (lf 118759873577048) (lf 3375405) (lf 3375405))) (node (node (lf 12416393367) (lf 1026916379263352860) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866527) (lf 1026916379263762478) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 127558583386206) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 103365904941104) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 1144039658134208540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 1135024762163740726) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 7674638246268285353998) (lf 8523735143) (lf 8523735143)) (node (lf 9060319260) (lf 140751985426520) (lf 9060319260) (lf 9060319260)))) (node (node (node (lf 1646725) (lf 1035926879268028468) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 9298185920734395400222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 46734814781461) (lf 1035941170838765646) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181958382) (lf 103364160110614) (lf 17181958382) (lf 17181958382))) (node (node (lf 14027202705) (lf 126452763508832) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995733) (lf 1144008871808598060) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725987057693) (lf 124807321780260) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227961) (lf 990900780410830918) (lf 3227961) (lf 3227961))) (node (node (lf 51129237020685) (lf 113254932594716) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277955) (lf 9371783757939645825076) (lf 13356277955) (lf 13356277955)) (node (lf 7047258153) (lf 990879888347725836) (lf 7047258153) (lf 7047258153)) (node (lf 3391851) (lf 936845485825196080) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583082487942) (lf 6641611579735509680158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921869) (lf 1026922976333365306) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577299093589848621104) (lf 1153040261392826382) (lf 13577299093589848621104) (lf 13577299093589848621104)) (node (lf 126452897726492) (lf 990900775981645894) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 1171595) (lf 138547391594550) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 9371729710346070769708) (lf 131403519221903) (lf 131403519221903)) (node (lf 990910679573217476) (lf 1135024762163822678) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293449) (lf 103365100175396) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 86865042718748) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 963865983540707374) (lf 3825655861) (lf 3825655861)) (node (lf 69825364353055) (lf 140752723509296) (lf 69825364353055) (lf 69825364353055)) (node (lf 3547567) (lf 846773497975144484) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 1144016568389681180) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1144013269855109172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133264657432618) (lf 972881982512627724) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3252619) (lf 8560172056890246201400) (lf 3252619) (lf 3252619))) (node (node (lf 11879653541) (lf 8412526032412612132894) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 963872581281824826) (lf 52232238784583) (lf 52232238784583)) (node (lf 1728691) (lf 990879888884596756) (lf 1728691) (lf 1728691)) (lf 1144001175697211422))))) (node (node (node (node (node (lf 286739) (lf 94566925910060) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 86866519310366) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465414) (lf 1026922976333529146) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564565) (lf 8560027921910960783380) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155085) (lf 927843786880041018) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 7896017206044386557996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721043) (lf 1144039658134208608) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260685) (lf 140748495519780) (lf 3260685) (lf 3260685))) (node (node (lf 810731505810817156) (lf 963857187447488540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 1144009971319881774) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944728738600517712) (lf 1044959920468590648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260743) (lf 1153018272636338212) (lf 3260743) (lf 3260743))) (node (node (lf 88521290481808) (lf 125351037075484) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 927843783054671926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 1153029266142167052) (lf 1958115) (lf 1958115)) (node (lf 3391869) (lf 1153042463234687032) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7158066364012550996100) (lf 1144008872278605868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 9297996769550045495326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412365) (lf 963886874261880908) (lf 53331750412365) (lf 53331750412365)) (node (lf 15571026104) (lf 140750240251924) (lf 15571026104) (lf 15571026104))) (node (node (lf 96216999387275) (lf 138547525812300) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457409680) (lf 7896044227642150830124) (lf 97318457409680) (lf 97318457409680)) (node (lf 118761685827734) (lf 1022413882368851988) (lf 118761685827734) (lf 118761685827734)) (node (lf 3490077) (lf 1044931881311469616) (lf 3490077) (lf 3490077))) (node (node (lf 963857191877664902) (lf 1035922479140667420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399665325) (lf 927837187193028654) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 972891875365814352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391829) (lf 972881984257458214) (lf 3391829) (lf 3391829))) (node (node (lf 88253503491431971867082756) (lf 117654187327516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 113256140750902) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 103364831592462) (lf 8389500973) (lf 8389500973)) (node (lf 94566925828124) (lf 140751448539216) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1630343) (lf 98964972421172) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 954849988864278558) (lf 103915728511117) (lf 103915728511117)) (node (lf 1745107) (lf 1144040757645852748) (lf 1745107) (lf 1745107)) (node (lf 140754468831452) (lf 936836693490270230) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 5435957261) (lf 1026937272199315540) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 9371873825534146887724) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832787659) (lf 124807724400708) (lf 14832787659) (lf 14832787659)) (node (lf 3522861) (lf 107764891516996) (lf 3522861) (lf 3522861))) (node (node (lf 12416458905) (lf 837768490630152220) (lf 12416458905) (lf 12416458905)) (node (lf 1144019321196232862) (lf 9371972905825460846638) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 972881984928546864) (lf 3490145) (lf 3490145))) (node (node (lf 56628540153895) (lf 6641602572536254922782) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 139646433230902) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 936853185627815950) (lf 7449731119) (lf 7449731119)) (node (lf 116557292929052) (lf 891820484667686980) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 1646745) (lf 8926101558) (lf 1646745) (lf 1646745)) (node (lf 11142049619144025096206) (lf 6641611587432091074604) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 102762974726248130400632900) (lf 9372081009808703979598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249067261) (lf 140750240268310) (lf 17249067261) (lf 17249067261))) (node (node (lf 1220755) (lf 1135032459349426276) (lf 1220755) (lf 1220755)) (node (lf 846777897163571364) (lf 810743594062610478) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16980353237) (lf 124807187578918) (lf 16980353237) (lf 16980353237)) (node (lf 3440955) (lf 1044949473497514064) (lf 3440955) (lf 3440955))) (node (node (lf 52228882882575) (lf 126450682740764) (lf 52228882882575) (lf 52228882882575)) (node (lf 8338874188302428700867) (lf 1035926877187440692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 7231916387398939181068) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3441009) (lf 936852088934760504) (lf 3441009) (lf 3441009))) (node (node (lf 3825541159) (lf 7822203200455068467230) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 7896134307331279798330) (lf 51132727140365) (lf 51132727140365)) (node (lf 958563) (lf 675621314274443284) (lf 958563) (lf 958563)) (node (lf 810734803271188510) (lf 990906273539784784) (lf 810734803271188510) (lf 810734803271188510))))) (node (node (node (node (lf 1335429) (lf 94563100622855) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 86867861487646) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 8486529196882861523002) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800663) (lf 7969822183543728963604) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000834017446539126980612) (lf 963872583899070522) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 837764092583657516) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 936839992696242214) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1134993975837704220) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7896044228741662457902) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098192) (lf 124808529936464) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391821) (lf 140750106165284) (lf 3391821) (lf 3391821))) (node (node (lf 10805772432) (lf 954876376337989660) (lf 10805772432) (lf 10805772432)) (node (lf 118211393151171) (lf 1026922976333217846) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 1153042460281896972) (lf 1859755) (lf 1859755)) (node (lf 3506557) (lf 120959031279708) (lf 3506557) (lf 3506557)))) (node (node (node (lf 565253) (lf 837765197128482862) (lf 565253) (lf 565253)) (node (lf 11068532859376786292772) (lf 963857187447865374) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510223433) (lf 1135023662652096588) (lf 6510223433) (lf 6510223433)) (node (lf 1007675) (lf 1153029266679037972) (lf 1007675) (lf 1007675))) (node (node (lf 113811198697611) (lf 963883578881130574) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 927836086473424940) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 1022413882503069718) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490079) (lf 936849888300892216) (lf 3490079) (lf 3490079))) (node (node (lf 3825410071) (lf 95661135872028) (lf 3825410071) (lf 3825410071)) (node (lf 103916332548268) (lf 954858784957300782) (lf 103916332548268) (lf 103916332548268)) (node (lf 130307766132901) (lf 124808529166416) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539285) (lf 855785096081768496) (lf 3539285) (lf 3539285))) (node (node (lf 99517413499043) (lf 1144031961552699420) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 1144027563506122806) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 972865489972428814) (lf 16980484269) (lf 16980484269)) (node (lf 98964972404764) (lf 17181409374) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1187975) (lf 98961147199495) (lf 1187975) (lf 1187975)) (node (lf 130304812884133) (lf 9371900839435329765406) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134467) (lf 9371900865823608832078) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 1044923084547358742) (lf 2089087) (lf 2089087))) (node (node (lf 11879456911) (lf 117656670437462) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 9371900847131911159852) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14765670602) (lf 124809335013468) (lf 14765670602) (lf 14765670602)) (node (lf 3457327) (lf 12751994974) (lf 3457327) (lf 3457327))) (node (node (lf 1302675) (lf 963869282075574300) (lf 1302675) (lf 1302675)) (node (lf 2621496) (lf 1026919677798301748) (lf 2621496) (lf 2621496)) (node (lf 1071984270166999206) (lf 747685508469276684) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457381) (lf 7674728336952530599984) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120682653817520134) (lf 7600833264370896437278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214667) (lf 1135033558256894006) (lf 5302214667) (lf 5302214667)) (node (lf 17114718415) (lf 7305793436785970806798) (lf 17114718415) (lf 17114718415)) (node (lf 117656804573212) (lf 990899676470018116) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1006739467) (lf 117656670355510) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 7600842279266732589100) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311307530437) (lf 1035944469373648980) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 8117504223624242528278) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 1135033558861054054) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163456660) (lf 7896017207143898185774) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690001951) (lf 103365904982064) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 140751985180760) (lf 3350935) (lf 3350935))) (node (node (lf 1288081172555022350) (lf 927843783054671900) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926090784102505085681668) (lf 9371873829932193398836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 7231952416195958210572) (lf 893003) (lf 893003)) (node (lf 3539313) (lf 972881985465417784) (lf 3539313) (lf 3539313))) (node (node (lf 3825606697) (lf 810734797969588254) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 9298086856935755857978) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974931) (lf 792721505279934484) (lf 974931) (lf 974931)) (node (lf 963857190736281630) (lf 140752253075548) (lf 963857190736281630) (lf 963857190736281630))))) (node (node (node (node (lf 1335431) (lf 954857687928700972) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 1144001175226859550) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967695) (lf 9371981919621785370682) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986667575) (lf 936852086518841364) (lf 7986667575) (lf 7986667575))) (node (node (lf 94567463469188) (lf 1135009369605242938) (lf 94567463469188) (lf 94567463469188)) (node (lf 401453) (lf 963864884029079596) (lf 401453) (lf 401453)) (node (lf 103367511432038939215151174) (lf 792710508485935116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 828759099197292592) (lf 3277077) (lf 3277077))) (node (node (lf 84023517438318590189256710) (lf 94561624227868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414197357163462698) (lf 9297996778346138517550) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1876195) (lf 12751495262) (lf 1876195) (lf 1876195)) (node (lf 3359055) (lf 855780697364103206) (lf 3359055) (lf 3359055))) (node (node (lf 12013838499) (lf 1035941170838618140) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 116553870311478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893029) (lf 6124994650483552600078) (lf 893029) (lf 893029)) (node (lf 3408255) (lf 990899682778251332) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1613957) (lf 954858787440328750) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 1144001175227039774) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791167120) (lf 1035945568885194828) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436586065756252) (lf 1153042460818767892) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 7600842263877932630150) (lf 1035941173053407310) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 1026915279751970860) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 1022435872735952918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162407) (lf 12752224416) (lf 3162407) (lf 3162407))) (node (node (lf 5973155865) (lf 954858784151683100) (lf 5973155865) (lf 5973155865)) (node (lf 138551150149804) (lf 9371900848231422787630) (lf 138551150149804) (lf 138551150149804)) (node (lf 1044961022799544484) (lf 124809066037336) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227993) (lf 882808892869345328) (lf 3227993) (lf 3227993))) (node (node (lf 125905692598437) (lf 139646433230876) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 117654187327542) (lf 13490512069) (lf 13490512069)) (node (lf 1040495) (lf 140748226936846) (lf 1040495) (lf 1040495)) (node (lf 102263507337244) (lf 1044949475510779984) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1187973) (lf 963869285229969460) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1026907583170740254) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 9298122896727891165262) (lf 1744981) (lf 1744981)) (node (lf 1720444884832075870) (lf 1153022669743390742) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14026940557) (lf 1144031962022789206) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1026915279752134700) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555767837) (lf 1022413883442593828) (lf 53332555767837) (lf 53332555767837)) (node (lf 3408183) (lf 1044942876427747396) (lf 3408183) (lf 3408183))) (node (node (lf 1532051) (lf 1144013269854748700) (lf 1532051) (lf 1532051)) (node (lf 1597507) (lf 7896044232040197341236) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 104464343203852) (lf 7047274597) (lf 7047274597)) (node (lf 3424615) (lf 7674737344151785357360) (lf 3424615) (lf 3424615))) (node (node (lf 783718705347707014) (lf 8412490003615593103390) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 954865381221695546) (lf 13893197963) (lf 13893197963)) (node (lf 7047094321) (lf 8117504219226196017166) (lf 7047094321) (lf 7047094321)) (node (lf 125353251864604) (lf 936857580453101638) (lf 125353251864604) (lf 125353251864604)))) (node (node (node (lf 1155211) (lf 125353251864630) (lf 1155211) (lf 1155211)) (node (lf 131403519221927) (lf 8412499018511429255212) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510599237781) (lf 9371981933915436531796) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 140747555454998) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 774706000279355420) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695318) (lf 95662612332590) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 69825364418639) (lf 1022435874480783408) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473729) (lf 127554087092318) (lf 3473729) (lf 3473729))) (node (node (lf 105014166282391) (lf 1026922976333217820) (lf 105014166282391) (lf 105014166282391)) (node (lf 954873085387358340) (lf 9371909858729212428340) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909355) (lf 103363489021964) (lf 909355) (lf 909355)) (node (lf 3473779) (lf 7674728341350577111096) (lf 3473779) (lf 3473779))) (node (node (lf 11879653543) (lf 7822230222052832739358) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 882793497827508244) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1134993975837704197)))) (node (node (node (node (lf 1597579) (lf 1026915281966759980) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 7896044219945569435678) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656526) (lf 113256140750924) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 15638143161) (lf 936853186030469140) (lf 15638143161) (lf 15638143161))) (node (node (lf 81604190059559036492267526) (lf 113258757996620) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526737) (lf 1135001672419295276) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 124805308334094) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 936845490254381104) (lf 3277079) (lf 3277079))) (node (node (lf 118208171532435) (lf 954857684640038940) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107379) (lf 963865983540887598) (lf 12685107379) (lf 12685107379)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069)) (node (lf 3490127) (lf 104466222465062) (lf 3490127) (lf 3490127))) (node (node (lf 8338730055520019054755) (lf 116554675683356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 138546787221558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 1153003977508569102) (lf 8389501029) (lf 8389501029)) (node (lf 3539327) (lf 972891881338503248) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 1035923580733145134) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 8412643126002923978782) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027391120) (lf 126450683084876) (lf 14027391120) (lf 14027391120)) (node (lf 141304224653533) (lf 828750302433181718) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973581) (lf 1144027564110495822) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 7822347323339725979692) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 124806382223408) (lf 14564384921) (lf 14564384921)) (node (lf 3391789) (lf 120958896832604) (lf 3391789) (lf 3391789))) (node (node (lf 14563877015) (lf 1035923578652311580) (lf 14563877015) (lf 14563877015)) (node (lf 140200551768223) (lf 1035923578652721198) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 17181728862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375457) (lf 1044938479454978096) (lf 3375457) (lf 3375457))) (node (node (lf 8412526037914533249156) (lf 1135033558256893980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 1144031961552699446) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 104466222268430) (lf 7449927759) (lf 7449927759)) (node (lf 113254932381701) (lf 120959030509660) (lf 113254932381701) (lf 113254932381701)))) (node (node (node (lf 1253521) (lf 1135006071070359604) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 9371972897029367824414) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133264076869) (lf 1135020364117311566) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754603065534) (lf 140750106050582) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 7674638256168252850316) (lf 126452897726560) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 8486529189186280128556) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718556749) (lf 1022424878559035428) (lf 68725718556749) (lf 68725718556749)) (node (lf 3277113) (lf 108862389338182) (lf 3277113) (lf 3277113))) (node (node (lf 156136825397268) (lf 116553870131228) (lf 156136825397268) (lf 156136825397268)) (node (lf 13624713411) (lf 927840484519936052) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 87970326233100) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 8560226095687728234544) (lf 3457387) (lf 3457387))) (node (node (lf 1035923583015338118) (lf 783713200205316126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1035930175722324026) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260282928) (lf 990869989656068110) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 138547391594524) (lf 140750776680518) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 11476787339) (lf 139646903238710) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 810742494550982700) (lf 105015105872015) (lf 105015105872015)) (node (lf 990910679573217428) (lf 1144031961552781398) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326217) (lf 104464611803172) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 837756396002066460) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 95663954509870) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690051161) (lf 124807187726392) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195205) (lf 855780697229885476) (lf 3195205) (lf 3195205))) (node (node (lf 12819095695) (lf 113254932774940) (lf 12819095695) (lf 12819095695)) (node (lf 1026937276696404100) (lf 9371972909123995729972) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1958125) (lf 104463000649740) (lf 1958125) (lf 1958125)) (node (lf 3449251) (lf 8117504242315940200504) (lf 3449251) (lf 3449251))) (node (node (lf 12416524453) (lf 8486313008707584557086) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 8412679170193105797178) (lf 44535523106831) (lf 44535523106831)) (node (lf 15168323762) (lf 87970863104020) (lf 15168323762) (lf 15168323762)) (lf 1144001175226662919))))))
set_option maxRecDepth 524288 in
private def p33929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x714142516380b2458602b818ea2bf0b042ff515d856e0ab444b83118c5e083c1885115a22a45621a5d1530695456e1068318a2b30abc17e82f49ed71b3c3744e1d9c3a0b2c7b546c98f2a1b228abc1a519b545562918d40a2a7412c378515189a640c28a7c033006e120424184ab09a2141a3abc4e9203d1c6e3ab877f0e35453625d84a08e9f1dac3a7514b8b7a14fa33cc77d0cf2012a39bc04b0e6e069a8a4c6010b3e144417581a10a4e18d48a3c74d0efe1e2a8a2c13d00d5450e24e8182a28344d48998624a27f1ccc34cc7810d3144ce0a391328ee71e243b985f6a27b123c45846938f061a4a89dc0e1022d44e609f8120a26f0e6c21146d98efe1b623bac77f0eea17da345c7810d151a0e3c18682a26b0524899c0d900d544c61e28620a25f052c311512d809606a439bc6b30ced19ee80986d6897312e4025867b0e711c8e39b877d0e4544ae47488ed00d544a6087816aa24f40041a65125829601aa891c5cf0cc9448626e850aa23f036c0c68067087944762d386388cbf174432f511b89ce191a88cc0d903191cc63bf8730a22f1d2438f46ed8dfa1bb288ac6db0eb31dac3ac5113852209aa3c9c7930dc6194e31686530be20c42888c583099d443e8258784863318bc18c510d81ba10fc03482aaa21743042c951098b3a42a2883c7890e811c5e3ca8716a137144c84d51058c1a16f43285103851e0d42880c3850a7d43fe2ab85daa087136c2d48089208543f61e1806aa1f719ec02546dd8efa1b72370c73d0dc119ce33986bc8ebf16dc328457d8ebe15f273bc1131ced1956315860f0ca943e622384ce8cd719ac3c350f78852177a87ac6730f0a18d2879c0b1083d43c619d90e28caf18b432b50ef80c6019c0c350ed8e1e19ac3a0850aa1d7170c32b50e983123be2873c62b0b4e0a4431c90e586a241163c387890de51d1e82287168cdf19bc3a350e38ba21992870c0ed025119662db8658889311242258026854f0cf433242a3854e018415150df8136107a86ec5c521b718b43088652a1b30f5c1e980268c6718b431990d7a1464356316860d0b7a194a2a1c5130a85434e28c85cb072a154a31ec6030c79197e19d865ea1a307ec0fa8534a19f146428e81d8a00b4014328475b8ce61d6c2be50cd810a055c1ec8026a1970cac2d78256a19309cc15450c7852e176a862c5570a81430e8508798a183146c28e8026a17f10ac7dc50bd8c1e13dc32850bb8f1a1c4e3b58712a173167421483cd01120fc285bc5db216b1e1c3c48764a1673ffc3b150b18b3a42742ed86c90f2a1d8a857c425083d42b62db90ab8c5a194a854c2970bbd429e28b85ab0a6942960cd81dea0db145c2d6906ca14742543c946cd8d9a42863bf8756a13f083c134509d84160a4c134475d8eba15f284dc3850a8542662b8857b0bbe098c205431985660c627fbc4471fed19463168650a12f083c14a8268a12b1e543c246cf8ed61b3a849c6cf0ed61e6a848c1d70b9a076a847c04503ae173482e467b8ec219ea2a3c35d073109de022854704ee0762846c03503ea064c0df40eb81b2063a049c031048e024a074c0eb01d217fa845c2b7064942262fe84a0a10f421c74b81f31d4d421e0f781f11d6542162a483bd20dd152e28c854b0b25420e0c981bca103145c28d8378a0ff07dc0fa8256a0fb41f476b83ab1dcd41f61d983af1da541b610c85929d0b08548364e799cf23a4c0f18e849cf307a40f68e78a0df0114837507b83e207b473d5079808a07e4035507781ce041a83ac3410ba20d12839c0e70286041a838c06300c2013c837c1db004a0e6a836c5cd050d41ae77d85d71dd141a628c85fea0cf0bb4186506585c20c32831c31d02b5418606981848d671e0c359505d83ea417282fc14703194176022819303b51c0e02281f703b91b963c087028d5b1b943c486ac8cdb0694336505b8b56192232cc62d0c22196282cc3c700d5415e2b5863b0e231e14360c6730dc61dc418885790bed15ae2b585710bee0c443ba877f0dcd19b6270836d0c0e0224288852b0e9a19b43608711046a15ec1f9505580be131224bc443095a125a829c4ad0a1141462e98422a09f053c0a98026a09b0f641cc504b8f2a1b8a824c62d0566184418c90150ca5411e8138506a08b1e5439f443b9fce10d621a80630875410e2139041879a0fc281fc38f004d40f67c48d7107ca3e2a81dc4270a1540e60448d80a06f0a441a842358b5208d2805c5110c12168c805503585fa0d3a819c2b705d940c625685068a67145c299502f8b0a1932816c69d0efa1a3a815c20d062940a63cf86fb86a219c633886faa04f3ffc39f502583123b02811c11302d5408631c85710621407e226901d87aa133a80dc6050b4e18d280cc62d2031404631690110ce61e1480386e50cd61e5c80cc6550cae17942b48634a00f0c4c2f59006a02f13d431684dd202219cc3c286370bca17ac32a8313202b1e5c809c7890dc9404631686e30f260c4c2f88654846b022411a500f89561344284500d85620c42805c1a50a553e5e1b68f96a013109c2835007862a15c431a47218d161e0439050058afa1e5c3aec7890eb9400e15e81daa0031bc47ffc7950f253ff6337879c9ff702246aa4ff9889a133a0c5c4d308cd06260c4805f03153fde27384ce9feb13ac1e68385080d3fce02f80650555) (ReplayFast.packedGroup 6 0xd12906c2b70bfd482e30184ad0c6e48263c38508a40f1e5c335863aa40b167c300863aa40708648455201870212828ffcff70b06446a8fec36106ed47ee2e4865ca3f3169c31a51f783123b428fac555070215328f9c55f23e315342a8857f0b9a479686891e503ad47be223847ca3db428c31a51eb8b9a15328f4c1970375479e07f846b0c761cb43c751e5832614d28f1c35d072d44ee26c914b084e44ec3c751e18c6a477e8878312a3bb168425686070886134c1b6846707d61c4c39551db8b920eec1e4854ca3b3111423e40a78442029c14451d783f6075a880c14306190e3603384bd071a44028eac4ad1fc51bbe1b786ef0095474e38e877ea3a316ac32351cf87760ef431051cd8b5614ca8e5c07d0165472607691c7827a04828e2c2070acd470e0dc8566a3833fcc101830ca37f0a24145821d03b546f60a18106a377087c19251b985620c4a8dbc0f3236b0b0400e815a817701f405d51b381d2041a858c5a1216146c62d3863a83170db425684430c0e062a8d7c6990ce946b603e80b4a35703b40ad51a9895618a28d3c3d51fed466e2d28638a323174432e514b89b245262d2863a8eff109c3bf513b8cde141a818c4d5206144de0fe81c2a26708142b3511d81da0482880c4a70942114409050b186da149205cc0cf01714266105857c8837162420d506586ba0e6a82bc5cf0cb940ae3159148a043171c84c500d8c56415a803c62b204101fe020807e9ffb0a7c8cd4ff58a2e46423cac013226d15b614990b08ad715b42b547898c56401a3c1c61322011e0626e8ebe8eff16fc7fa477d8a263ff23bdc62f20191de601d913a8eef144c8a5476b840644ca3b4c62f20551d86315911c8ea704f4186474d8b7642723a5c1ff20c90c5631783148a4b144429241018056040229fc5130a7d06a601681a8835700b40d541a7805a069a1b7c02f06dd0dc60178370811f00a4047408b8052022a046c0290119046601d8118822f00ec08b411580760452082c02b0209027e01c809e814700e405140a180720282052c0390149073601e81cc839f00f40e741cb807a072a1b9c02f06e506b601681ac820700ac0814389807e0e221c3c03f070d0e2e01f838a8a83144c2a046bf8f121afa352c7890d491c3e3c4870e8e4f1e2439347498f121d2a33fc7950cfd1c1e3ca87528d571e5435546bb8ec21aea343c7610d0d1a463b086908dfb1d8438346b98efa1ae234ec77d0d391a563be86948d8f1bf436346a98dfa1aa2396c7490e591c563a487148d5f1d2435746a78e921a9a2bec76b0af91cf63b587688da71dfc36947298efe1ca2380c77f0e991bbe37787008e771bbc39d47098dde1c2235ac73d0d690f463c183d08dff1e0c37f46b78f021ada2fbc77b0bed1dc63bc85f68e171ddc2fb467f8ee217da1e8c70b07a1012e33f804a8cfb19f402546778cee012a33ac675009546961b685a10c0e0fcc043825d034214aa862c5b50a264312875c62d21d50c4e3178312862f18bc18b463b8c5618ea31cc62b0c71149e28885268a531444294452b8a2214aa336c5a90cd94136023904c881f011c2075139808644e2852c045214909de0fb8276a11f07d48475091808a4242049c0d50125434628b90d08a8f011c2a350cb8432432a870c04321c142f62e190bca10707d48415073806641ca842c1fb210941de019907683af01140eb41d9808a07620edc04503b5077e02281de8737011c1cd439f808e0e7a1ccc04707310e5e0238396873b011c1ce41dd808a07720dec0350379400e0229002812f00c404b4095806202520cfc51d033d0d9e28d8366821700cc085410980660422083c033020d02de02080b68177010405d45538a32154a091c0430245049602181248253010c09441278086049a05cc041017102ce02080b2816b010405a409980620262090c04302410436019810c8a6b145c29a45378a2e14da2a8c5190aa1153e28c854e8a9b14642a641bb806a06ea0e1c035038506fe01a81be838300d40e04379806e0de21bbc03706ed0df601b837c86f700dc1bd437f806e0dfa80dc62b203514e628b8538a33301048cc4017806a005a867c045219d420601b9080a34715fc32e407f816601fc040c0810b25468614a829714f5467e1cd851b06ca17fa112c58f044a088c2ff919d889e11440134ffd8b7a150238fcffd0e3d466606884112331466e10a80d101ae0a1c82e8258881f103c8265199810202d28cbc041008a0a1a8cac5170a6a188c0ff9182a327168c0d2822ea313462402384a6a32314742c781bf04b1463e1e684270815315e8c784f109da315a8c7cc5f09ee31f28c6c4bb0c49462e76a85231d0544de00f83d7226d462625384a306ca0e628c3c149031d461609f813d0c49460e310862302960c328c0c4470bfd005e0298017037d45fe6ab8df502ba3b3287ac62b21e9441e28985c10c2a45fa3c3d1070f0d45fe0e485408f2718ac3c946e39106137c44446738ce61b8a8bec6cd04d145ee300859f0c6b18ac31a51798f0e1e24379834ea2ef1b54361c76b0d8545d67878e1b05963da28b9c3851a4545c617d834ea2df00cc01a9032a2db40041a7516b841e0c6231bc62b0c6d4036107900ca12b08e42c947938c6a42543c9471d8ed61c7287ad0f50dc545a63c886710699435e31590d70c69459e24d85fea2cb)) (q (ReplayFast.packedGroup 6 0xde29afc55f0c4d48d61c290bd09ee1e6c38e8406925b4d7c4a086030c02181449b892d0b3224f428b9181056e24bc498893309b210b431c878d0f0a1c4c825915b0632244c2bd85ad246a0da41f5535fa6be250c9b7c6670d014db63339056a6d30bec2558624a6cf1c543b65363852e0d329afd363128224cc9b3893d085a4da42db8609125a181c49b85a10f361e5c39e90130bbe139c9af85af052e244a9b3d367125a182c49b9363128216ac49985e5215a1e6c3cb873d202616dc2cd842d0bbe0a5c48984e70c9a0cac8dc8930a6cf4d8c4a085ab12664da43cd93670e7a244c0dc85350aaa4dae2db859b085a17629b4c5e521594d9e3cd873d126616a414b85b7085a177a9b2c20d062d4d8e9b187970cd64cfa9b1c601127a145c302892d0c0624dc2f2875f0f561eb427684f509e224e447c89350976054c8c082b9207d4d7e326935f06520cb4498820d12254d862aa828f0bb54d7e2f5864d06520c5c498535d87b20de299ec28f26794d6e14b9359a05242aa9abd33f26a613945905355856e4d520b5c6af02d54d5681982e7028604229a9c5990c714d460dc85ad04ad4d3e3a48764a69b0f1c21e534b9ffe42aa99fd33f0b32136431c46c78d8e1dba9a4c5570a494cfe2cc933ea68f1844497534582aa0d2299fd33f0c714d0e26e8638a68342cc328533f89ba24ca99ec1a104ad4cee1ea90f8a67311342ff523f8b5a48fa99bd0b30bb118f626a863ca52f10d421f80d10845046e010801b02364a5a99ac13d26670494078c0f101de17fa998c07501960252997c21d03aa4cb62e68284a65711dc991532988c64c9e0708104a64b0ae4186532382820422896c5ad0a691ade010801d02e2056a358c3c7087d0dce34186ff011e0dcc114851f038510861e1852c8837106c21041cd8b9219920d4c03d005a064489681cd0d6e1ac433a855b035144c61e39130a643037421f531f81ae10f2936c06524d94c7608a800703954c6e0a3818ea63305d4330531780c6063a98ac5d1067e198a989c0db087a019c0c746818d024c4697e8660a61f412c986c6f1069d44b601685590aae44b2340d30b0d020a548c890571dd22c6e215842d16354c2e82b8434a6131134250530180d2018421e474b8e960962340d057086a4644980868108624c22340d19126024c2c32e85b30d0210b42cd85df0df71bec3b7530b88564c269818ee88d034644980868126064c1677c8ee90a023bd2340d3031df23ba498182a3045210bc2818eef260a0aa406a80cf1ac636dc037808f0d021a2c050816502ce3944983c0ed22714c1603281e1040608140fe81f71d6a3bec7438e95005a064401e93050cee19d435986b70352069c2ab82fd039d4c16099812f1c06394407292c0a60703641548065031d4c0633092fd1d514bfe0699186a5fb05d40c452fb88ee4be60748108a563166495852f781ba10f497ac06905514bce81a904525e31664977c6050c690d561aa85db0e7a1bda976c5830b22095a975c5af0c994ba60f5802d007604bc87d52e788de17fa971c12d01c2059c08192e3014114b62968378a5cb11dc23884cea5c71a5434752e18a620de296fc0f30bfd4b7620a843ca5b7065c0df52d985be041a96bc1f503ad4b5623c8108a5a701842b352d1890a1312967c0e702114b3675b86431da11a1e3438102a597034421c52c980ee0252963c06f01420234962c6830d194b0e03780a2a58311dc08440b580ea032c05a46539ffe412c32952bf8de61bc48098fff0ca54af631792bb0afa1ba43cd8652a57717b42f992b9a1564ade80a8316a56b035c04a503fa33a4a5c250811f207d4ace0fe81bea56342dc31d52afa1b249fa956c1ff03794aae15792a985fa0b3a953c60309aa18da87ec03721f94a961a180b106894a8e8a38524a54317c418b529f81823a7a94ec0c31b454a6e22684a2a533169c3018634a52f467425151e78c0a479a94ac60d21aa430c3bb5293841e09aa832c3b720c94a4632b928fa04e142a946c14502194a2e8518638a51302240b15287895a03fc942c44308d14a0e069809882030404940c6930d3549fe2e58592a4fb032c04c527b8da60b4293cc6d324ef182c93ac2fd055e49ce07f82d0a4e3411481a526f83da43ea295c5a10a551a1e3438696a4db017c1545269a1f649a2935c1130c2e4982934c7390969499e3a18508a4cb16bc1958648a4c70714136526185fa0abc17b525f8cae1d7c2b485e50c7549762d78648a4b706841b48538a4b3172c1ca854ca4af06943048526a4ab171432b52538c0618da928c21504b5493e10a8288a49b08542c9524b834a0b3a924c33b0cc914ae1b6852a844b0adc112908aa48f0c7c2ff52458c76428c3af52438e4e1e5a8d8c605236148e615786052471490609c8120a47f06e429a523d839209a291dd0c3220d48e628986150ee942662e39098a46f15542a75235837214e2919c6050c6d48c633f8784a45f164412d522d85660c4a915c13f024d48a60fc81dca44f01840328186a21705640ab832322150e36222847e82d305a41c684a307aa173c04d80ed083e0484912c05f087d488e15b82e8a44313f4875521f884a142a127c24f0b25487609d812082d31134251810f02d1486e1568312a43306e490bc5ad0a7148562e98592a427183c25692118ebe409c284520f863a) (ReplayFast.packedGroup 6 0xaec86c5483879a0faaa40c29723f251fe85a85dea8fb0a542ed428b82820612141c28b0b160a0aa3dc5bb04d551e62d5864ca05f40bc84554778f2e51d6809922ca8e313eca38437b8a36145c1bd53498b2e4d22813c75f204e1432a39c0cd235951c632c90230d5e1e72a37c01f0046056aa36cd7f02ba388aa35d469133e137c4c2546989ca138c6144fdb841e412262bcc571919376e6ed8fe307fe3f6aa33c73f1ffe42f2a22c3ab06b20ff4a22544f860e513c08a52df872e50cc1cd40f581ea4b7a046c3e702ba01bc04653c180ca4f02046c0bf011908f611e8592a8cb00bc1d590faa8c70eec0354739a1f61ce425b546184fe472aa2fc3c5086d097e1e1837684ab09542c2825ea5c30f0c970545d8a92076aa2dc1bb1bba06faa2cc0d30129515e1ae83b706ed515606383e50119514e103806aa8a30524066818ca89f1b84350544d82e2049aa25c06f017e0282a24c3bb072d511e0768124a88b124c1c354438b9e198aa20c0e720a950fe0cb82c0a87b002c009806a85af0b5c2ff543b80be018416a830ca8730f14a1bc0db086d50d601f83590ddd50ce2e5854e80f70b8c839407980f201ec2c953ad83ea4eb2a18c265013d506e015941aa85f05fc8e5542d84920a8a96ac0e725a950ae03783e5011d50a601880d300d5104620884170b251c161e2843e86df0e8c1ac838706de1bfc3824653841a194aa13c61105fa449c8555425865a4baa13ec36106f909c6138827d0b254b06012839103b141560a292c08357018c82a419183c606440d55423888a12ec240505981ba4162a08c25704ba035404a54078b1e145c28e9163012a018406a81bf04ad4a564d389b313260e1494a53cfa79e26c294ac9b7136226cc9e79294a793500c9e451638b1e50928b0c5af22c6163c2fd942322c2501ca0882e8a2c3163ca0c9160a84b0974959825aa847458c66154218bae332aa0fc12d01c20452a0ec3c52641506e87d86970205506601a803104b950562c785fb0a2e147412d825727965052959c5170a3a4aca98bc067262d505e1e08378a82b0ba40df5413827203940845411a8160504075825aa81f05040c7540d867e1992a05c14101a6063a66fc02f005a337aa04c1910e6d501e0a3818f01b2034c12d540584f20aa2a01c013009e0252a00cccd19a2140c66553ff8d3e045a7fac0571fe94ff60a0810ca7f70c4c0af86a70dd54fe6073810a820f04e408353d18a2e14749e84d05a0961b42681cd051a060f9464c53f7882a0e629fac523198d04f609e85f909454fce28c851d03b54f9e66793e719994fc628b851d040206fa9f7c20104b14f5e66384631999458e9e18643065a16bc9eb9162a7db145c28d847506f54f5e02b8ff519a9458e2d7832d2786190c66a916327ad445630a9107039244529f5c7af0f6201aa3d5c7ab0f5a01aa9f4c3bf06f14f9e2828ccaa79700cc9e553e5828604329f1c3bf27b14f8628b851918ea155c63b53df8f2e4f768098312a2c345847fa93dd031e4f1c31353dd9fea461a9edcccf192605749c68ca4a79f155c4d95161a79e051c8b053d981ae10fa9ebd3cf230e18929ead13323054f4e27b8a3c9a6f054c69b517389fa314246fc5870b1a17e428c80430082011c46f84a9084623448b988b4a7a307fc0df4d37829e430265ccd231a6e123c65c53cf9fea4c6a9e6c20706194f2e07393c980ee43029e3c5170a324f1603380650acd4f0e2c685f9099d3fd603080d901a63fd29e0c061031d4efe23b928ca2e713dc8b953bd8c86133a9ddc3c72773037421e53b5a2b6367e8a98350893f00ec24f8d9e9b7715fc2c28288994712d437e8738893f328c01f803d1baa36ec24f85490c42188c24e9334a353066c1604ddd8b5a14ca24fc03d1b7600fc6ea8ca31bba076c010819b093e4ed40924ddd807e375403480652352377424e839b004604928d4c03d1b7607e40fd91a8820f039408353b787aa107a24fc49f0bfd4ed6033806520dd4ece0fc81daa763039409c8124a75f152431053ad832606ea9d5c1bf211a08042a74325857a088c19251d78aa6475c2a653a98a720804299538d828a41da9bac0cd23953ece06c9186927f0db49ba493983fe070a49ac3290c9124ce22285fe8f07144c3c148f99266250c49a833d11f24e342268939125e044c22a8129127e0624726493f89de24ea49ad38d089a24e42298933128619940e685cf127e0e7c49a838502aa23e427c8fb2a74f173c15353a58e7a431a9d1c66b25e14e868fc90b5218d4e7e15786170cfd4e7601081d6835307b40d4539ba30213a29ccd0e1272f13bc0898e4ca72b0e042128418a72704f409353918f1a1cf42ec538da71a05643d687ab02ae43042ff538f83123b929c6c93312864e2c49a8155064223e449d84f3085610d47da538b8b9e0c843324933926624ea9c4d1ed21554e1e0d79354a70b0e5425053838b5a096a9bfc3cd080d4d1e2aa85d8a67f47b43284933a68e16dc9bf86510f2e19ac99f89410f3a19bc3cd873d270624cc216859b0bbe0a5c48985af0c9a134428553838656244c14b859d0bbe10b4499538189ce19329bfc4f502aa23e29bec5570b6a431a9bdd0ab0aee0c5a9bcc297045d431e2ce90c687c30f841195377a3fa0ddc1ae84a0a6eb14941f587150ea14dce10081c2925b24b449d53718786))) (q (q (ReplayFast.packedGroup 6 0xa0a2b9c62d0ae556a6a5a94d2ab3b18bc809959ca7a717148555173a2e613ec9e95173a2e629429a5d34b0f0917de27186368af31b9c2bc45738ae617dc3ba86ed0af31e649bd45738af215caad3c18300fa02daa5cd4b90ef556967d48f9908c6386aad1c15902ae4302ad0d4932aa94bd603192f4ab3f3ebc6e281671cbd56762f98772ab37110c2b55599877e0dfaacbc36d180d565614b829514e90406070812d020146be8d78116ab270cfc89154f1865253c2ac8d51123ad1b16a9a850f0cde1b12ac7c7430a1d56360a4818cab170cec8dd5589851e0d4aa8ec5c90a9949362d7916124993f8614a951c9f3f3e7c3218fe0ab0f0f041bf55858e7a1d12ac1c76f0ce2556aac0c2950b76177aabfc037006a14e2a78c33b29e150362e8940caafb355475d83e51d7155ee99893b68e23082c14895348ad718ac15986170ad61c4431a500d8566180c8065579a91a17fa2f9c5790be60c5a806c443201955de1478258aaeb1554ab7557389161dd2ab8c4ab2adf0bec313556d863a3afaab5c36d290555a607f8860aacf174c20f452f8a5e16c293ad27510fd55962aa83690a65558e571855715c9558688791f8a01b185c806555f85fa0b42aaec045008e154a35dc59104b1072e0e586bb0d3d556e14a8350a6c707243a65045a3f241149b1410182020452931c5c924c6153aaacc0e90215457e011802522bd555e2149482aaab03d40ad555387aa43ca18ac20f06291dc62318eea8e5b119c3968770aaa3083ca9b554b8b72552aaa7c5d307aa164aaa6c17503091b1e36385deaa9710a42ec52378372097c00f94108d9b16ec367873d0e9a48dc863454184d21b342a0410f821e12a2aa4c6cf0e7a09a42ed9237838a48da1a5c20f052a0d2c18b54dd85725372aa3c5c90a9d3de621293b69c230f041bb4e0d9ef2383470854dd842e5372aa2c41f2a87160c2c8825c86c30d8412f5521842a5482aa0c2972769548628b85ad2432548412f553f852e0d42a9ed30f245954ee01a803104a954dea9b8350aa73107c1e5857c87bb0f742ef55378de6404c18a425fa432097c91f4c458b36165c6225535811216a411950cdaa4a06bc866910a9b5f39240b38daeaa67369c72081671d8154c60ae8ebe9ef3384423084651ef154be14a8b049d630a544f54e0f9b62392c0b38ef09c1b383422f8e0e9b4b3ac471f81671b4954b66f28dff02ce364aa95cd5f1a86059c6a4414382864b3a901c327240543de2dc90f6aa533a9471e81671b45549e03c8094aa4b504403b825caa471194709552186be164aa8fc35f06f954762dd85daaa37157c2a741bba75206ec1bb551986be0ddaa8bc33929e154562af91f32a27515c29b5505852e5412a88c0470726009a0ecc1f903b1543e2cb855726fa4d3c92b550d8e0e1d8aa85c2850506174c8d654db840a0aaa7c1d4db099d38467c18e1108c63deaa84c0430082060aa83c0dd0555541614a8a7ca273422489c84a883774ea403483c3037614d2a81c59d0465540606782aaa75314e49d481baa9ff13ec32a50f38ba643caa7ec077012d53ee86394f98eb61d8a956c2b729f2039c81992ad05d153e615b9355037a01940ff810905d153de10782b3039253d617a82690d9e1b6aa79c5550bb553c610f908aa2fb170414a917ca9df02ac20d40e581ca048aa76d393024e04e417454eb8c223ffc82590ab0aee0c62a74d17b0f0a412c7ff86010b3e478418a85f10aee42aaa73c59f0c02149aa3ec5bb28f953961ed8026a9c7114c1ec84cea9c3009c02394c6a9bf00941b294c6a9bb06bc0cf54db8bf2164a8bec1c922fa532aa6cc5b7052e509a8c9c2910416464aa6bc20f22f6443c18c54d5834a08349bc54d38c6a1e148258611063215dc9c454d1877a0e5a87fc29521fd533e2e282952052195aa66c01d042e5042a65c557220d53261589364a55f146495752078b32481a8f6c59923d950d61d19434a89f04bca2754158b025052905c4d52415484e2769212a33f011c8cf54818b325202a3ec59928f9501e2c09406a57713ec811411b80b2046a920c0e5248148d62e192348ae715cc95d456d8b7615b2a63c5c923ad53162db90daa857030ca1554c389ba51a29e4c03127914b1e05f92c6a65304c499454b389ea1962a51c0d52965523e10094a28a5b0f1c296545d877a523a817c329205d4b560a292d4a58707eca2e4ff58b023fd28b1c58122c51e0e2df8782a53f02fc961529d81864a7a498c0c925391df6306877c8ef304b43bc47778c1a1dda47cc8f9126153060a092ce893f00e424f53ed87824fb28f1c3b723c5103e1dc840ea11f064c8474547876e151a841c035210552fe14a94baa2d30a548b492f0a40f481c86d548d857652328f6d1ed21b552f62cd8c28a9770d2c3bd54b98dda1e4431b54b7865a1922a5ac5690ae24ae2892c203224952ce0fe8243055552c60a192f8a95f035c04c54ad807604c433c54ab8a6606f2a54c06900c60aaa051c0050145529e2c1841ea94b174c20e54a38a6206faa50c0d50131527e06791caa93b162c2c88422a937036c0c7549981ae4b22a4bc57f0b16095aa4ac0db230d41661029058a92702140418592a923036c21f548f8a8a104c1cc548d8572009aa45c5450b25522601281bca5af064c96b4d0585621dec68282d0a90f055c01354858572) (ReplayFast.packedGroup 6 0x302421d8a2509e62f7c60484272cfa30542d2897922422d6c3a0568d80fa056ab43d67b0e8159f65ef84e7087630244bc84db085a4cec21a967583123b8a877d0ef29214cde2db93370ebd59c606c82aaac9f42d4ac0535b8b6e4d6a556c5a51559514e30091f8962b0f1ca29443b8876302238fc3d52c8510ee21d8bed162a1c7c60096710e7e3ffc607964eace32f7c216843b17da2c5438f8c01234e2fe425684d30a0e13b4b27d36d182d487e14b90f6a2a3109c275915088772f7c213871f180213ac1fb8b15087613442738bf9095a141c39f8fff217a305c33384351fd510ee5ef84270e3e300427583f712f2136c21d52018356517a607c4ed0c1e1d7a58acc1517be169460a96751812303c60b871f180213b431c87850f1e2c54337921e962b30246078c170e3e300430784ed1ffe42f43288bed0b8a554c58a50438856166428387870c75303e60a967518121664607833f162a4d4c3c6873d2b0210b45ef4c0f8b32199489185d117da2c5421595810eca2f7c387866b09b2303ca414aad89ca18e238fcc09155a59c48218c1709e248045fc871f09562f7c26990092c9e1cfa38fc44d155a410c60b84f12ce212845ef8b9107020f342138611080e1c7c3285201955a480460a83f70976111427384a10a8e11f2900d20117bd593e7ff86510c222e42900d2012086305a900caad089a13c421383cd0b4a59c4b278bf90c7a180c3c6913b0e3a12ac9008406ac9f2ab422684f1084e0f342d29671097625e42508b5b0702593a556d67d17da0f547fb8b9117da59c41ea968717be30248218c170c2242ac3cd873d085a166cac085df162a0a5caff8aacad170efc94b5689843a553ab43c75717d95a16157860b0ee559f6b3e8c14ad070a541059502acfb1664b3e5681a0ae305ab3fc555216159f660a96752086305c5c8928b298959ee3358638aceb2f7c2728978a08759d4b3c8c0917be30548918bed0b3610aca068b1512f22d6c3b2958096b71364387866b2906410c919920506d22d6ab3cc6670cc159d6a06967102fa2f7c58a96752cef30549b78c08aceb166c14a8c09085a177c3b2866b0c7a2fe4b39c4450976128a607c369181d45a617e9168981f1d8490292f116b72ab4607921916b559c62db85bb182e503458a566f81620f54827838f20a150260f19408a63b1a7435c931cacdb01bc04f566b848e5282b34c4c90bfd599e19592eaaccb050483b56638d2e0412b30c0d50555485610f9214acbf539c8a39204acbb06842aa90a6acb7136c591565989ce5092b01d60304b5595e0bc8286acab0a6c0d456538e7a1ba2a0dc0e128355586ab0915aa75b429c9d6854eaca3404c33583190ae218d2aebc5fb2bad17de30185f68237014408d452b8c0e14aa2a1c60d0a85574e30195d2a163181c8584c458b32311292bc5a324ad593e38c84069bff569c06781829abf3bc46ff815d1abd57b615995ed22d559362aa963eaa274b5ca89564b9ff2407c82656498b5655fab23c78d0e265902b22c673062d10de02f8436ac8702c48285641884e520ab1fc5b908561762b1ec5b50bb142262ff84a9211204fcb1dc0f1024158e61b48555239958de8098310a1ef166c87b5635a3be18dab19c92b296e255ab18cff70b061932b17d1470c7558b610b81d6ac570d741bc56298856177ab13c42d0b36177ab12c5b70bb1588e2cd8abaac4313c481d537f884e4dfab0fcc1b203e309aab2c03d00760be29b0c5d92aca0fba9a8d23f26c24d42b0ec3790905496e31785c5041e15f211ad25b0469586e26d850a984310ac2168c20ac3310b45af561789e243aab0ac3c10905584e17d82f4ac230da424154b78b5e52dab06c5d32c19410604485a92081583e2a38480ac1b02c4143500989e24022b05c39509515826278842b0a0d58161069604ab530accad44e2f88b611647175607842a0a1ab02c5b72091580e9988286abf317342a74fdba8de0e6211bc237048a164a396c51106da1cb233fc2fb2bf114562e28fda856b145415a867ea70708649c14393889a57f41c984a0ac03083c0448293062e19cca8155ff8ba64932afec519267157ee1b49482825303bc094510f862e443c31d55f9838a0bd2afbc4df240d57d62db91eca6ab0adc17680e726a908c62cd829307ba08c2918c51124624812af9c38f06cd57c61168d8ea4f749ec3c551f18a66515c8f8439385720e4c82755ef841a4122af6c1c90dce1b6417a55eb8042056a8fac3cd0bb247d420355e3889a578aaf4c0f10251579e2719206a01b138c80652078b6e481a94cc20d2532443c18b55e58652422c2c28934abc70e549c29307095157862e18650844b0ca411255df80ee516295cc5c5041e4ae2aeed49302b51d6e33285891ff1171e2e383cd0eb5576e2c5825aa9cb538ca7284cea6f73ffc825937a8a8716f42a155d98b2e15f2aebc51721060b9aaeacc410852317aae2d5c516c9574e26f9148aba34c54ae155cf832e17faae6c6431ecd572e1b68ed4ab9316441ec83db2832009aae3c44d248d57162148b6cab87198483a865cab833fe42c683db2aa956fe32986bcab7b26141b689b0ab7700dc0198e0cab730b6c2ff55b7877e106291ec20b052248f2adacc4109c226d2ad9c44d02fa128aad8d4af276d56be01a803305d956b62148c5081cb04e407255ab8162)) (q (ReplayFast.packedGroup 6 0x165c17d91612e2e0d529f2d721027a344483cd079239f190c33450798bf2187423e4cabae42344422b8d1d1956118c30e8d389a3b0b8c9f24cfd9a8234742918ce2827b33f428c851d0406076cb90858d0a2e146c6a08d1d19c633ac2918621191e2f340a581c90a7a58bc5a38d2514be473c09e90f307313ff69fa8cd299fb5c842c3858f0a2e160428c851b1a8234746718cfd0a4623a464785d7052e0a543108d3315c62d1c0a591311ffa41e467582870a7a4fdc6924cf7829a05448604ca7994e33dab90c61b19aa4714031931aa38b145c28c91c4ae1b145c28e970cae3f324c65f822d19750a8602d8057054132666768cd9045a3262372c6e5070d33761b484809953337468082cb19515c5623c9714ac5f059488c8cd491db12ac240413d8a2e23b447480dd040617ec28c83b92256449409e919ea7eb4fd465d4cf5ac5e1492167c2b1059d329e653846319e932766718cfd045a3272b8ec5170a324b4e03192d2ae3710b456e57198b6a4e82b5dc5190a365aeab8bc297159d558e28b85192ac55c561e0837aae27175c67e57118cd2188ab87c5170a3a0904b86c1fd037950866699421197d5c2e2fc85170a360f0423f837cabe318941e49132aad30f242b354a7aad21f8a93dd27b1c05519e7438d63045a3aa293dc15d1ac53f7e14a8f4c9fbb034c12c4fd98afe529a788c031006a3c44af88f629def16b42af85349d233b343218eb68c7749ec31d4de3897618826efcef71d2137663bf871b0f0522760ad8447003a539244ccfe71bbe0ffc7ee443b88762242447cdd9080a3f62442cfeb1fbe0ffc6f1443b88765c2c44e443b8876226402880552e12223c26284ed23fe22140278047008a010402a8619087e1544216841b02d23f5c1c288868877011c021843b089a12a221dd70b113a12ac447860f09da221426c9467110e0f5421d5467a8ce4022b85c04f008e010402a970502d25b9c443843d08565c2444784eb070a3f5ab84c44d0a855b9e1ea96e68877224402780470082015444284d9087610fc20e443b8b6610ec3285707879a48d2b82c5c92ab95c0e76e83ff1dc55c061dd83c508315bfe87996e12c853bde77b853d1dbd5bf6a71904e8df70a5437d9580ad47169cb5151138416444ab7dc61122b15be6a8d85b08a87010c02384a8821f18340e490dd0f361e643ac86d9021e150aae6c6670cb93dfeae68f7ea3cb546c2d6855f23c95bde2af9512adeb12ec2745387a18217fc2298447270e009ab79c1891d6d5bc62818ec8addf05c476456ed8956143aa31c04728c55bae0e4909b0eaa578e809916a8e5b181c269872c84db11341ea960b2bc5028e02586790e121a3c051838884cf09b42bb826684d3170413456e98b8a1e4ab73c5cf0845563e394958e8d8f166c2dd82930d8e54d2b72d0d521861df2b71c5e521555b861dc839aadbf183c27d8650adbb17ac31a509b8c26426aabcc58d07b655e2b6dc4430c1e15caaf6c6152bd95b661eb80ad0845576628895d8adaf1674a7d56458b3a59149bc56d58f0a18e2b69c6ed0f2218e21fac0d70d610fb61fa856f07d95b463bd96531fc15b3eae991470a55534e268933aa56f1804a6947938f265b3c2f592b6ad9f42ac2f28792ad9b166431a56cb8aa6153c1b194d084d345ac0e48f6b04d15b2610081bc80f301e404956c78112358ab62c3750905426e2df909aad870f641b342d38c1603fc16956c181fe37ca87ac077004d0c8e19383228beb17d42f485770ad243d418b56bf806a00cc17554b185ce52c41764323856e56bc19149c5852e2712b5ec59b2b01544e2e4951d2a26153aa04c03d28114c3e987915aad770ef41cc50998a224262b5cc57f08315ac6b5890b086470c8c90147878f0e142ab5bc4250a1d5ad67aa85231e0d51ce0b994728f0f1e1c902560b8b960e54b05817b08455ace27884ed17cd5ac68a395d2ad5f134490256ad8f0a3ffc32c56ab89ae134c4c550998b464262b54c38f08314e969d2879aad4f13d492a5285895a4a12b52c0d525915a8e105875cad4343540b452a18cae1d7c2bb92a0ad3f138c31d47278e4e1d02233c44308cd5a763cd9254ad371644a084467895a119a087c2f90702043ab4cc5f123c142ee2cb84df06da42ecae956978b6e195ab4ac29328f55a4e2ab8782a06310ac31e878720615a46215850aac9f593c8a450bba176555ab40c4e9203959de2ab963cab530a54ac1d0e522f548462159580a3bb0e448eb50cd8c2256a2191c32321993f361c784a8982f1d6429f4c15ab0651f2604c4e322f218da5fcc4f524212f7e85990aa97230db47e64b5b884e0f348ee416982d2302221dc42d208d05a65ef8b5b182e10ec5c8816917f2134c21d8bed8f3a19bc216850a96b72d6cb3b4a25886a3ba221dcb5b182a2fb421d8667182d10ee21d8a2509ea30225f6cc090876289427984f52d022fb2b47c5cf08312d6e5ad8bdea35701f48d54b918cb22e42b3ec41921ef0eec1cd505389de414a81dc4f320752d6e0b48bf909be18c421d8a2516b62fb460484e9031213cc7784c01852a43da5adcc090c6205a45fc843b144a13a480f8c0112f313bc905416988762894604844712f259f460a84dd16b62fb45ef842d2d1e1e143c786ab0cde142c28784ef09ea12ac6008169182d5a3e604967d182a16649a1897896b7) (q (ReplayFast.packedGroup 6 0x4aca09ed02921a904ae09e812b19aa058c312971d230d058e572812b8a3204ac5e88517179a0bc42aa817717a6167c8bd878d0e7a058c1478c9082c705e428b812b179a05dc5e982f10aaa45ec3c6874f29ce0684440858f0b0209649e5812b12d6163c2c08517179a05dc5e982f10aaa45ec3c6874f29ce06840bc8259010e18042cf852506d21e44338878f0d4e04f42fc85fb20562d441a782cb0c32058c24084e3176905e609588810a2e2f340bb8bd305e215548bd878d0e9e539c0d0813d0bf62a8492b8b5105d6163c2c38b83188e05e41488b0716920a1a0bcc51702562f340bb958317a505de0bb82f1188e04ac28b8bcd0b0e163c28e916115425b245c181ad19e6335c0d28b5106520d141a1828724fa05e4b8f41ada2c204ac14b8aa082ef0bc40958517179a04f42fd851d06aa06b45e9916115425b241738176835b155428c8bd10a2e2f34300965f034206b414785b525610d56095896b02561604268864d17a613945d042f18a3204ac5e88517179a155c0958517179a34641788bd322c22a84688835519c206945a88329068a05d46694355a2c2145c28e970f03820ca4647834285e318c433441ad8a2e2f3409e858f0bf6160412b82e7154205de8ab8b50825705dc095813d0a2e1464af8862282ef218c334412b8b0e163c0bb812b05e206b41a2835502fe0a1a1aac5190a3a076c623806100ca063c66941ad86aa05dc095831d05e104ae2fd813d168e32842c7858702ee465c1aa812b19ee0c74658412b86aa218c0bb8b47027a0cc46478c9911d606b4095858f0b020c0c66083331fba063a475c555027a23ac66f41ad8662326464781ac91d75c5431341ad8aaa04f42c785810c4e5c540d68333281609620d6c5550a2e41ec7fe8cbf1976331c47583af19520a5c0d64ca98d660a6c33b4ca1ad7e218264cc13d0bf60bac647c58f0b0e146482e8c8e968f0b0c2c7858702ee465c28c851d168e2d2414381db00ca41da5a4c0330a3a146c03e80e7004d2d1e161817710c60d542c3858f0a322d1c82e8a7d05092d1e161886306aa04f46548a7d863a0cc2178c5870b1e0a146238d1882ef0bc428b851d19b205dcb649505169233e20bbc2f119b232844a18a7d10c62d2c28c851d03be04f42fd82eb01ee32645a3950519e633941a4817705e632ba5a3c517168e45ec3c786a71686137465f8cbb045a058a64cca7d027a3264a058cc0994329f428b8b47027a14740e08ca115e5336666c82f110c62d2c1aa832725e62bca66cc2f110c62d2c28b8b470b3e180458c8cb385664782431c35522c2218c1948cb3068654141518cf299670d54431832922c204f42fd85170a32147466c8cb303b64174623806105d6189cb8a9187197e3ff414b8ae299b30ca48b0813d0bf65c3c1758b83051e458409e85170c4e5c547d98cd9276a3ff45714cd98a2e3ff46094cb38b0e163c647c285050e05fc1a24ae5827a188a431d16105e204f428b851d0382218c6808cd9191e32cc66d8ce722c2145c571851915ca04f42c3858f0aae341c62393c72e3a0a1c09e8cc102f20632673d1610a2e2b8c28c8ae5027a155c5c18d0699b7218c1aa9161027a0a5c6768b83027a16342fc93bd0c4532ce5a381a514f9323e43191610a2e04f45bf8a8d0a322e042ab82971a0e33b45c1d71d29b5218e8b085170a32323c17e8b8110c621845c18cf7196306246624c8f86aa146464782fd1701323e8b0851705fa0c745c14c478a321474290c1fb03b50d566478d0b0a420d546749161027a161c2c785fb0a2e0d141a18b8305ce575cb86965719852e0e5ae8a8d16fe456c374873d26f90d5609e8cff19660d5417e886119ee06246614521827a33fc29082fd027a0d5467f8cb30b0e16342c0886122150d562fd8cff19661464b5f82e705d233dc82e83548a4314846588c4706891486674813d19fe163c2fd85170b02146428e82f319ce076c82e81fb20fe0b9c66d8d11151a2dfc5c18b5d0a425582674c13d05fa33fa659c043008a4202648c5b50bb5323e28c813d0bf633fc68582fd17020b9c174905d19ce0bcc6589241188f05dc6614355a4824202178c5190a3a09840ef8355068633a40e4813d1a0241e417883110dd21b0c6478c9122c22b944e08711188d323e28c851d04c2077c1aa834319d2145c0e48c8f29ae41e2650c2fd034a33621aac5190a3a09840ef93d11942098409e851906aa07244788cf7069234041798cc5196604ec88c4ca184c214649eb8355039223c467b8349198a33cc9ba826519414f5e28c851d04c2077c9e8cce9063a339a840ccb105e6339a83cc16903922c62692c6150b8253da5a4c5170a322d242ab8b469a3b019c034830c9a27155c643413d827a344c8404d1b828e0c34030931a9a27344c8b0813d2e42018c03483bf05564c6ca104ca7994e3322689c5170a3604f4a0b972119e319a43104ceb8a2e146c9f44cab828e03aa653ccbd0a7a334a422c8451a8123ce28c851d27652116675853d1a490d5644088f30392211209ec51d0a2e04f40ff81bd22c24f4417086691a2504f609e8669027a329c83c835522c2558c14b8caa994f04f41aa861d27c219a48b09563052e329c655ccf104060aac06c8cc2994f458468e8ca704060aac06c93d719490d5609e97211a3632ac9f286690a3231dc2da851718ea) (ReplayFast.packedGroup 6 0x164019803700b60c346908ce11a3e201a690c033006e21f468fc55705fa3e14a918f7c9a23344467b81a51a2934667ff86d09a2b08a43f681230c9e015c0198035006e016c14b82ab1e0e3c0477e8e0508ca473c7824d11845233dc02b805b05560a5c42687ed00ae00dc02e836d10b210fc2168f4e99ef1fb40918035006e33dc42d96490a6e341c42f8555100a180c2db93a099ef048c01880351a22345440f82150b6e33dc47385af04b20a3ca13887699ef048c67b92f09a2b1fb43058123006a00dcb2485370abe341c4068823104a137c66c4d118246344468a964929b221f2688c035006e406c3c6873d1a2a344429c4d158246536443b4d118c6208a40918035006e16c429b85551a1716dc8634d07806a00dc90b48c9a362451c80548ad8fda22941b6882500ae00c401b87df0cda022442f8d7306660adc0aa96bf20be35623f6c7ed115a341c3f888c89a0f00dc0199423024600d443b8ce510de14dc2aa88670b3216dc688879b0e7a17642168872919322b43f68035006e341c46488e7242e2092464c123006600dc2cc94c50f2e19ac46486389a0f048c67cd4c518ab1e7c46bc6712a7d235601d8c54915b1fb40918035006e21b446385370a7215542d688170b6e431c85994c48f8b13943e247ed9a0e00cc01b87ed19f222b426892050fe221f2456c8ad115e134490287f111c122be01b803319f122b609180370066508c45788ad0f3a19bc01980371a2923262688cf8915b048c01b8033284622b4457c4ed115e111c3f8901d2d5e2352461c60122951fb6091886d11861fb445648c390da341c3cc87970da6404c46b88171192230c44448d791ae514c46548d7a2b6235c0d282af0c124aa2464cce122f6232a461c123006200d48ad8817042a16dc2cb92b71196335c2d7832d04b22154460c28f284d22b632c81228fdb230c27884ed09ea22b446087ed07aa1134b0590d51191341e6858d069a2b111c241900f0901342e01b803328461e147ff81231a1621bc688cc0f10e5342e09186110f0a3ffc8564d078f0a3ffc09194c510d9235e42a888911ae45ba67bc7851ffe531443b48d790aa0ca444448bd8c86360a459c28921220a0a3fec44709011fa62169390824722cc3f480370066111c24188a909ce23d42d284d1090212ac47181232846235c02c8057006a016c02e843f085a554c45e84eb208616e48a786010e8a44ac39e93470a6d048e02c8057030e22cc3f480370066508c46b87fd11c6003402c8123272e21fa3f8c033006e111c27384828fd333dc0198037088e503424084830fe212ac26884e70ff21fa42d286390f1e19bc216850e9a0300cc01b96bf19ff17f42414cf9888e120a67bd0f1001600340b2815a916722cca06800d001633da674c59919d11dc601980370ee133de878815a8ee33b543b88dfc99431744ae648b3919a32844594cf5831e33b626b8dfc91671f8c45988cd11ea138c43092530f161b4c30592749167233445986691943016402b964911d2063c6504ceb806e3b543218eb89943238c02b803700ba22a421f836d085a3b4a459c87f119a33ac67688f50c0622cc474859f1942209c5728cb311353286301887f2ac2226c15b8ca099db015c02d94b7104e22a43f182ab09c23c42675cceb11ea52dc676882699e70ca48b74ced80b2015c01887e31152063cb634ceb89a221fc4668603116623a490287852096328415b922d113532861618ca105f6180c60487e299d313ac8184ce79126592444b4ce590ee592443e4ce18656335a66fd1330c452b96193916e91e301bc05f8ae52cd922ce01a80372c92545447a88f12afe14dc2da85ad0aaa4e8441348af99be22bc27688b299bf13c427b88ce99b70db48054c17982e1e3266cc5990c65335e10a85af2831334e66987ef09ee1faa669c4fb09fa22c2667d0fd24320aaa025c359009650d4384845725a20e1a65dc0d11975331e0fd83bd0a92159a1dbc3b72c5532ee1dc92dc9973424492781d6996f11c42ff4cb58c22256249fc5a1127d32c66588fc907fe3f1a658c40508023f12657c3e908be309a629c3c718a5072e1ac8386822b072c08a4ca98c32335264cd02d283d0bc606782f08e47145c28c856686f70ec42198723096506b60d6837b0a2e146c64c437b835a0dec64f85170a364dc46759421019e0bc46624ca585ca4fc264cd31706f132462c3858d083d3156096941a98a7145c28c913288d7110c235428b81a60a2a623c0d32b192f466a097131a652d26028818e86f70dec5a481ad0a2e146c5e8970b06f12f4604d81ad0b0e163428c8ceb083e151c5e88b07960e34bc1ff8d2297a306b49f685190a8e17e4250813b16a2145c6298c5518a2155c0d693ed0a2e33ac28d937117a12e0e3008b8297a334f469885031a712e0e2cf8cf496a332e45a88489091a32d25a8cd21092632da09dc13b28992d2604d81ad0b0e16342fc851919a233ac20f8ccb0a8e100466493c327da3334a0084a1091231421aac04301da0d525a3cca5199e0574649437b835a039c1bd847b27850dee1bd806702112c1e20084051a3d2b96962808a894b17e40218047094923ae0a0949a910301045a448638a32146cb7043558a3a146c01890f484eb07dc13a90ce85e309e4a1741ad998e4bf468a4179828e55320bbd4ad0d1d058e2fd970f05d2))))) (q (q (q (ReplayFast.packedGroup 6 0xdc3eb8efd1aca3cdc6778819034a148ca7d83df109920663ed96490c66216ca6c8ce48faf1b8c026805700b60aa43ed96490c661ebc40c8ce7103e1f5a3d7c6e3009a015c02d82a90fb621243d7881f903e0c747ef481f80b2015c01980310c86063c40ec31d22fd2066371829523261b0c37b8350902f165c2e290ff216643523edc817009a015c01a805b10320aa43ed8f0690330a5437148178dc60a543ed8633009a015c0198035006e016c1548e0b1032217c40b82cb104a0d3468386f711ce1cf42cb96b508b12066026805700b60aa401986e31fbe193c01a8343063a40ca40bc7db0c661b8c2e2862d009a015c018803700b608a4105859d034a0a944738f551ada33ec4098765114a0f7c3ae4813806a00dcabf85370b2a53ca3f6c3e71e9d1f6e32786688f8b509c43246e38dc6013431988410b6e1eec40087db06521f123edc04d0c66210437187bb100216dc019803520661f1641595ef105d1eee026805700b60cb4154953a8f67190c74146e3809a18cc42086e30fe220da371c04d105218cc4209649107a015c0198035006e016c15486e31002069414b8f071e023bf4702864308ca3c12371c04d00ae016c1548633108216dc01880350b5e432c12c882f0412412441546338dc61f6c3198ae5056e5afc17d87b30c0621b43b888168f6716dc8f69045100d18ce3dd87db0c66137c3e246338f76204c30287db0b3200d431b8633240e1e1443c886d1ffe545485688770bde0db48f387b28f771f6c45088670c06579c3dd46e38fb601343718833106e574c3c28fff0fd91b8e3ed881911121b8c4328603240d20662cc82c890271f6c42388550c0657da3f6d4c510551f6e3f688af09a22034607804d006600dca1187da901b166494547ed915e13442cc8033006e508c94588cf0c1e42b23edc83921ba21ba3e5c4d10c71126e30784ed267d0b2610796e882470724b7d40fda14618da026c12301fa013457282c9093621f444b8525a8ee531224dc04d01fa048c57287ed08ba1e147ff904b298a42b443285f10625117630196cc8593013407e832d19ad013616480fd0fda048c02686070c06339422e8ce7056e5afc235c2fb0ee11176091960519c901363e582c9009a03f415b845d00ae00cc01a803700b60aac14b8d1508d6339424d8f4105de3cdc30d85231e7d11ae292964901fa1fb40918033006a57bc3b8889305f60bbc23587b68f9716dc091452588ba048c43e9605112d013609182c908ba03f4ad7849b0fda01343ef8cf30f6e57bc15985bd2db61f6cafe87ca809b0b2407e96bf08ba14940264771852e449ca62404d859203f402c8057009a00c401a803700b62294456808911ce14dc66782970c3635b2292c1230fda03f4b5f82fb2b5e117424d85252c9233cc449846b88d6220a292d4eb2619126e3f68ce510fa1ecc433846b806200dc1b6808909c222f46c3445d81fa47e43c8867108ba11ac8b896be88d703f43f682ad056e4a64432445dabea048a22dc5810b1e16342748f82859303f40918807059220943f68603219a202415b96bf05f630243d342c9824603f440386110fda18b402b8033006e0174b248cf3103e2024288860705660b242cb94c50f361e6438987750886206480f880d102610e41b684292aae116c71442c9ac92207c3f6805900ae00dc268880d031e0db46758ed881fb1fb467b8d1101fa201402c8057006600dc40687a7031e0db407f8df6858b449c32b40fd842a0b241628d110fda33dc3038059006200d402d830d08d61e6c3cc87970f3e1d3c36986d90ce203f443e85af0353440c12c40fda02603f442f8ce1245a212207ec1230c22165c2db87ed0c0e14443168261006200d401b82af05fa5becb4282d108ba03f478485251ade06a4062942688d708543f68123006600c4006800f006a531443e884722c216bc6708cd70f66096416088650c8603fc1588e2721aa5b6c13d827310f221bc2a985ff09361892164c2c509a21fb467b8607024648143c28fff298a211c1648cd910f10b2643392050f161ca43f686070a22048c316836d2d9e5ac485d855510d24964437860f088611ac1648774858b0b143b887ed058a574c3c28fff006600dc67b836d09be38acb67812300b2016ca62830d108e0b2c7bd47718246213497887851ffe531443344598b6e176a162cd1119ee1fb402c8057006a00dc02d805d058a201442f85af27d6191c42c818f09ae462c77986190ee10b161628cf708b221f42e687ed02461844856879b0f321d3c36c96fb038a153cb3f88a488b31fb402c8057006600dc22c881d0b5e191c30c861b031e383417e87b310e603fc676481d88b234443f68cf70c0e1444091862d00b200cc01b805b061a201c30882af05fa42b4add87990c321dd47178f8688b30b142e685191a2233dc3f6845700b2015c006800f006e016c02e854d061a189c262849b24b217fc21e82c119c2201c406881d05fa0db42168f76858b33dc28f87ed00b2015c019805b00ba159c162885d0fb603fc67a88dc858b34440918031006a0b14402885f042a16bc12c828f02790b1668f81230c1a1fb467b86070a22016402d830d0aae1fb4091862d006600d401b8d211c6a381c7168e1308b20bf416287750af22192690c7ed006e03fc69082fd0f6534867c284651ef9347e6888cf70fda) (ReplayFast.packedGroup 6 0x303a3efc14525f51f465108a1909b2289a3b6d1170ed91a460058b14870f051465b92f8800b1a4437e80a1000a0e1a3e5c5970b322f2a1b8c35907460dc23ddc029017e19d23dbc44522991c6e29f871b080d1eae00585d3072a154cb2196d903aa43648ce811f09511e9e27895e08f4313d494796968ea7051423892f88dc7002cad193388d7f16e439e871d085247d2319c3cd0b72101a2e3c07d0f29118e2318c8d09b6270a231c4d909ca26da117c59d04160a4c11743e198ea06941f086d1209653221f0cc750c124aac5da42a1801617f4b7e84cf05720af42c1832f0c99017619382e680b7002c2fe85432be6009a02cc02d24dd015e0988116809b10b42148be8806f16bc12a825b032a06fa01ac00b00d6449410286228067002c06e9059224a188a018c135091a059c25b913f0ef100460058043228900362bf858b04b9002e0058753009a00d401b800d105e20ac008883d0a6e48643f8880122b6157c374883f0e7a16d4409401180160134006882f10560acc008859f001f18048f0400d801a0a54008820f0ea6166402b863922f618d426885eb0c060c44374904b0e7a1bc41a682fb1a02231c2dd8812801b003400580110ea600dc4049219052a560c449400d80620134008800d0016003c02d8033112618040eb85bb27421554aa387b680af1d4c3c28791209619c418b834d055a0becb5f4033841600442d387530066411431a82fb0f0a5afc82582ad062d00ce01880110b4e1d4c2f586030c020c441a588c70dda0bec3c887cb1a0100c60188035006e14dc2aa820b052200442d3800b0c56220c2dd881327421d942f3866b0d7e5a8c1f08638806300d401b85370aaa0a440198010801b002c0088633009a00d401b8843113600c44138291001a23a429b8555006716ec40993a10eca17acb1b40318c661d4c02c8057006e016c02e921922560036008800b0c66226c026884329ae21fa005c753006600d481983270016013400682971001003614a800b80b200340aa81210ea6015c019803520660614005804d01660c9c15080110062016c02e84630f421e9c3e88d511bde368c71e806f017e1eac87384d51d4a027497144638ea6015c02c8033006a40cc0c2804d064e0a840188d511bde32fc0ae920d09923a8a008c7530dc618cc0268033006200d447a8841114a118c0089033064e20943ef85a904160a440448711192a325c35e85c711724e9c37188a50ea60044019803520660c9c41287df01120134420829108c6016402b8031030a3542008c7bb0dc6225c43e805b009a003c0eb88410c6623d413488ef2a8e157c00847bb8dc6013414a884088c71d4c231803724320042231c04d05410046371804d10820a54026805700b60aa4371863311ea239c2cb804d001e016c02e87bb0ace17248eb85550dc60134420863311ea00447f087652026118c30d905688c71b8c02688410ea64574b5f40118dc6015c0198011006e017445c83972846232c21e88e108563d3c7048f6108c618647ac47bb8dc621f402d804d001e075c420863311ea551c477855703923c6a3dbc8950aae224a3a9c7530c661b8c47a804d10861edc978878d0e7a1664ac088e30c6610b44544753809a1d4c3db86e310824bc43c88671206a20aa3a9c2950f6e1b8c026805900ae016c15487bb10821d4c186887d05fa3cbc19e94bf112d1d4e3dd86e3009a1fe400580570166016c15487b700b200cc01a818d1bde368c7528e7b02ce0b2c71e87531d2d1eee3db90e525e11ede02688290f6e18cc43087bb108e016c00781d70b9e0a54371885f274e2124ad4826910b6546c42e47bb809a20a414a805700b60aa4371885f0b3200cc01b805d10a2216421e842b2b021d9433592a710aa508c42b84eb1eb91ede3f3800b009a015c0598829052a016c1548059001a06346d18ea502ce048471e46e3809a015c02d82a90f760a5c37187b71e811eee3db8031006a095402688010dc60a547a046e38cce1b8a3dbc6e30f6e199c3f147b780b2015c3dd818f009a0cb41508329006220bc40487b70522354404488828fc71b8c8fd87e32c92016c02e85668fc71eec19686e30fc6013415087f1100a016402b818f006200d4a334805809a2004403826910451fc60268297052a20023f1c04d001e016c0eb95468fb7191c2d7832e84d3083c13447bb8f761b8c333964900b601742b391828faf182492547bb8dc61ece33391fa8dc718cc371805900ae00cc01880350fc6063c3eb87bb1bd635340ae87b31cf91f5e31987e300b2015c0c786e3009a210c0198031104e0a841488def1aa23a640ae86431d451eee31987d70f7621823ebc63300b2015c0c7804d108600cc01a805b05520a548658def11360b2ca5f46e38c661b8c3f888cc8dc718ccb2488e908ae1b8c3eb805900ae00cc01b818f294e37da3ebc633009a210c01b94b719e6209c150834305223d0a3e2ccb11ba2374c1fe8dce8f5f0b548c146e38c6622a41b688cc8c671b8c2e282950c66083c95f83508c671b8c14a804d00ae016c15487db0b8a18cc3278035006e1ebc67987bb19ce20241a188651dfe3d0c86e852327491ebe3718295009a015c02d82a90fb6171401a87d72a76432c3e287ae8faf1f5c37182950b8a2014a1388068faf1674371820b052a013402b805b055217143168031006a)) (q (ReplayFast.packedGroup 6 0xd4c4eb8cd715c620845668ad7124a135c9098ad31a022a6c55b879b0f3a1e7c2cd873d0cde19c4b12850f069e1554ab84adf8c0a43321a9ccd702ca0c3c1a28352958b13d4b4b4a9b99ae2b8c86a8d0715be13c41368ac4951706742c94a778de640d21a9ca9b06a62aac66b852515c50d4e56b8cd715c62a6c30890ad0f2e19ac1a98a7715c2166467b863894ef0ca41928ceb25590d4e66b8ae31536184485687990db22a2cb7d82fd06a633bc53b82a3052a3cba677c1c515ae335c5718611215a1e7c338879b0e3a16dc10f8d39158a10ac2788f6d2602541c1418d3d01a24d347b943539536335c5718611215a1e6436c8a8b2df6071417e8ad70f3e19c43cd871d0b6e33ec30d8353043e34e45628cef085613c47db91c11a7b0714141828501361734206853d15bd0d4e66b8ae30c2242b417e879f0ce229dc14a835299f72a6c66b8ae30c2242b43cc86d915165bec0e282fd0f3e19c467d8d3914ee0a8c7ef4d39843e174cac4828499f72b5c5628cef217d20864108cfb09ce34e45698ff90542163499c4cfb99ae2b8c5708ab719f634f40aa8aaa9a7b1e4c54d4cd799ae2b5a69cd1a7158a139c56b842b09d62adc21a8fe709b6249269bc4db156d34c615883169a5f13d477c4d2387b2229a68ac4d90f25335e340866715c2166468a8a77281a275c66b8ad309de2adc2168d2189b2347eb43850a9a2b33dc4674d118c06215a66bd40d21e22aac6508ae115360acc226859923c2180c56696730f6e12ec9208cd69a0f196454d4d01885a2ada67dc4e5124911f62ff847d06d206b267bc4dd124933d69a585f699e752c403281ff25f20ba2677cd1d260210f4676c05f061933ae273902e99cf26dc216898c99cb5c6c55e48ab915610b44724ce18b3610b42f14cd983ae07e40fd862299af0edc24046c784161b1a474c72924cd0f762db820d052e194c47492bd0ec60f723c9c611056653aca5a96d4839f08343c940098012073a667c067244932fe100820705d532de90c8c869963166c216963c8b5316a485440fd81fa303a64bc5bd11793256b0a847e98eb42ac604d01523712ed610a962c962b0b9c15c81d695cb166c39e83dd0af912de09884b7227e015a47ad16d0cb123762dc842b11b9045628b85fe8007400481b400183ca4c74347809f0002000c08a48ef867a1982392c55f0c4511a639286d10c1603fc41c936908d123a610685b7052e56fca81427d876e09f4ac384a091cf083c2dd82950b325524374878d11c70c442f596cc91c30d448a9877a846b022438986c3046a0fb246ec5072b0a1762467c599052a439431c48cd8b324a2c60748cb80ee056a463c1ff061922f68558797202619ac31b85eb200d22e62148856915f194c35e882e915b181c9a443ef805200bc1e6859b08520fba42dc85b0f0522a62d68219064e06e4a92410185e60402005c00b270d229e0059578914b002ca31489d80162272450c00b2df9226e005966e9133002cac8439380160e4a44bc00b209d225600594e4844b002c112489380165442444c00b29c1220e005948490ff002ca46487d8016521a43cc00b1a6d21de00592ae90e7002c81f486f80164672436c00b228121a600591348ed7002c3b5486780164362224c00b0891219600590c0804f002c013406b801601aa3f6c8650fda3d6c1f28f508fdb0fa43f648659ad635a41f18d6690c350f40ad48518746214242fcd79045a3c3a42ec5f92c2206b242dd0c3217918a60ee922903f618a242cc5110c120abc3b947218bf257a21cfc453089a0e7a219c4010a02059c21987212895215e2d2964e80630ec40184855828a4be2429c5fd2271214601694088b431684ab548418c02210241ec5971079168e2d194d49047135c4114633885218ca391c3c70e4521362cf92b6859f181416748498b125b2a423c4d52d5520e6305883883970e8c0e5405d856e0172227c44f2be5210e05f966c846315ec11848418c5648c241fc5ad246d20f62da90fe90730ac493948378c0a52e2419c5832b9120be2ce93789057166caab482980160f241029134800b059c09680e1092600149ff40318a0600c2413c66b20260ac49778571062d208e3059286903f002cad147e78082011c20d87e69027111425d847e8fcf1f9c45588bf11ca109c41184db0fc91f9e409881f0fcd2096190815a9047010441347e78fce204c00c805506f2227c028804f030e1f0ca0184db1033357477183e51da91f9e409881910461f9c3f588530c0a20943cb866b2296227a412c4f50cb221aa3f3c819104a204c3f384dd0f791f9e3f38812904f375c028804f008e0634b814823904e204c40c88230fd6221c80b87c2904f204c40c8051009e011c0208829113e061c3de84dd104e3b741ff8db090530adc40988190a2e010c26c88250fd613d499c88b11ce6044c435482780a2013c0c38ee2904b206440984d90fcf13c43f348199026209440c88bb114e109c028804f030e1f8426d8ee290330054009881902b52096409881f0fd622ec42984f528f25a5c3cb879f202619c41a88297102a0cac8dc88869047204c40fc4f11011204e40988b490330ca4a3c48138fe613f4404c8010ff1201e2478dda900b39ac1ff8e7090030144027818c8ff3011c0208ee51b660ffc76f47f18a0a3b923f3c047008222623f1d2a72146) (q (ReplayFast.packedGroup 6 0xffa22fc45f195e28b40898b968ce719cc3808d8f07c6361a380c3e507ce3f42339cfcb1b160fa47f445e9910a10041fe8dd480d34c544908069124e245c48c96eb122514a633393108933217c7a0449785d60cba1b7c5cf2d510a861c0930880d3415c48e404b8ce6125c0d0810f0e021d243ce866f0f321cc436c879b0e7a1d643a784970b6e19cc2fd85fd05ae068408782b9055a1844ab287512d92420c0de862700d201940f084ab05421e941a989230b2e0dbc48e94330096249a1b7c4f108561432025c5570a7e58949b585270a5234dc1b78431085e17a402584ed022212623a8c749092e1e6c33982db021e51e426885b70ea2246c491842d1c5615ec824475183420a823a4c673092e068408794c50e0316dc48b820d115d19ce24b870112c619cc3cb9697181e4354278896112ce09b44ae46738e0206e44b285970342125c4b1942509a217ec2fe82d70e9219cc2f2860d0c1e149c4b389610aaa4964313895d095613c42158d668ce71d240dc870112ca125c856879b0f3a1cf433786728e03125c0dc942509a217ec2fe82d705720aeca62879b0f3a1d3c39e866f0ce626c43ec89870b364dac21685552b02189c49e84ab2c12265443395fe8ce7068424b942509a206d42d785fb0bfa0b5c15c82bb0ce61ef44c287010aaa155c3138989095658244bf88770b962ed42a747018f7a165c2938fe12c7e24b4380897e8ce7125c0d082db0b5e0ae415d852b2702165c4cf87c726d610b441985572b0226843848936892f125c4b586730e2b199ca5b4701910657fa339c4970342043c1568917041a591224bc5fb0bfa0b5c16d81a1021e125c339866720b6341a339c2a11255125e16d81a105720aeca1294b70372134433387e5137a165c4c68ce709ce20cc4d2852b06da1d4438087150ece20acac0899b2bfe250a17ac62f041e16eca7c9580854308348ad8673105d043e15b8e1d12f6256415c85fd0bf60ab44ba810f0cce25f43088f010f361e6439e86d90542125c2aa862705f60b5c17a90a7038a25dc2cb855702d2153c2e685cb11f248444b74497856e0ae44ac8f010f361cf49b5896c85430adc15c895912ea38744bd810f0cce25f4780879d0cde1e6c39e84ab054225c44b6859b085a134c3d08e052b02141c47f89731dfa23e2150c10f056e0ae44ac89751c3a25ec333897d1e021e6c39e85b72cb224642ce82970bbe10ac8d3896e821f0adc70e897b296e25d44ac87b9057225b4784897d1e021e643ce87310cde3c5c15091ff09a225c424b8973021e25bc27890091f863cbe25595b2821f0adc3dc8959057217f4156826d113605a408788f8892f25644be861109da125c8a88fc3070225bc38f83429e2f0624788c3451da13c2634089749c3b0adc4ba85fd056e0ae44ac8e1d12fa3c043cb866b05763c249a94f018c224f4c32c94b311f213b447f8efd12e5387615c82bb056e17f478089751c3a25bc7848f11067e23e42cc842b2b021d94387866b0ec2481448c897724320da4a41896c9e230adc2fe82bb057225d470e896f1e1223fc27989750b3210ac68f4e1d8bfa0adc15d82b91e12387448c87611e0f0a5c8724e1d8b9e0adc3dc88831c3a1804301897712e248647128375043621fa70ec5990bfa0adc15d82b912ea3c0478485cf0f72220c4ac8f070c6e23e43c6878f067e08543ac873d0cde23fc4b68e25085a25dc28787871c3a12ac2778169270a25ca784c7b909a22252783c2950b7616642e792b10c6e15543c6923f0d9e1d6439e89771c3a56040b4842521be498a782c26106813c0687188f9056e448c4b78959057207340b481df039225d414a842b1e2e4bdc7924efda81a25f43dc84f1113625ba76ac7672c7d3a5e1df843e9cff5b0c0134e6b841a169cb6e83169c6b0f347154e2f852e29c2716cab1095a2aca715c59b0e7a1c4c1f596390bb11a460a380db0d2138a610a8e258a2e16b42c94e1d8b6a18542ab85d9272a14fa384c5cd24991a262db8c748a6348ec86e43ff817e00121d1c07d01060a221c4c53129124b821acc3a306b20ffca1583890e121a2213bc19304ee0f0c298908326ba08da58ac149098907ee96b81fb1629384e91a85d710b538362e6951a844f089c2c94e0789ae303c92192849c0b12b460784ed208d37de8dc90152dbd076e0cd81da9bb7130c26090772c39375e54c811315a1374e76983e91ab52aae8cf8aab073537466d68e8f04ca3a7a6e7c6110c1a183c5dd4d838562360a680c42d1a0136ce067806a844f0674113801b0581368e2ab8c3e9b070abc5c64d738b922b8a6b7c04503f601aa6b5c3b72b6e0dfa6b3d0472d2d35960cb81c0965316ec2dc85b516513506a1183b70f6d34f62148b269a73261421489929a6f181c2934d0785725b243114d0188522b0a026c04d17b610ac5ea4cfb89e23faa67bc0b11b750f865b98acf07c22fea381c703033d33be30882f499d7065c29c4cd7852630fc1348b9a98b3553c10e945727512b8e2af93ac95c32abc55c878315652b5e27984ef18b12b4e8b984f509e213b451d4acd9d5a39fc1658df4956f130c0354aab8046009416049d780d20194262452393ae148c70e4a9b971e072458949d79c4a0b2c7b9435386a62b5a492c60f09f61d7a1a9c9251a6e0d4c5558cd715c62adc0aa89d7104313d45f68ac486a7) (ReplayFast.packedGroup 6 0x109421a92970b8e32ec0ad89311f371bec7cd850f0e82404c33583130c722c5a7cdcb41167a2c4430096348d2f1a5c9db85c702fe056a34bcd451a8e093c3d2908719ce41f471e815b00fa352487d86770d2e38ee3598007820a001c07081a71c7538f667390870f4a50340bf81df1c7e028c34993271c793dde2bf858b0b0e56e412c4f5d8122190c2368f5786623a7e9238587063a1992237c46f070d152e28d858d1d3d11be16e854a812311bc04884c127b2173cabd446f812211bc72ac471203933fe28d85190b1a0e6c70444839ab60574771446f8986187426086190122173c241846f1caa50747ab83b719fe0ba48cf943303ee42346d995449eaf5a3c20d954303fa36ca72ac2551ebe38241db8cff05d2467c84694329c13173c6b4446f8c323774237901c8907024442e85cf0cca199c260861909063e0a6b4d2972d1d120e91f8ddd066211bc70e41b7920210b448440918c32120c89681b10122461c0c4804f1141024630c84831bba44b40db81b10a2e4b9c23c923f098613046b4940300d6024407984489ad310d46b48def9be636f67738eba9ad3199c18f83309aa33a8c6a88dee8907120c2618f9b1ad2461c0698da30f8e16042c78ff505ca09626b4cd691986120c7cd8d691eee4bb487c4da384aa3dec7bb4d6989863e6c3e3858d21f10ffe6d18f5d1c1236f46b48f5707fe39527d2c1f703b5120e7d984c30982186411484831f3611c47d284cf010a160cb4d4fa5a77207f47bb94a31b664fcc28d839706b11f0e21587c29f3713047c1c44729c65872241c4c3049208e424187c70b1a161c7c147c78f8e46ca241c2390492130442e8f870cb6164c22384829f0f19947c2c58921f13df628b84791eee14e261ecc2118b630842148c3c9ef716042c7825a9eef051407492d9070d3dce009815a9ec33a642eb8eba9ebf160c9174a678afe576a224c44914cd37ce6aa95311be53b9e69c842d085625fa127c3bb073908ee11d824e992704fc999454b828a46ca241d35d09050d660d68ca7193e332c664835919250d8eaa3951d06c6152a6e8d447030535460ae8d509ac305746b04a67ad8a009a3f6c5d1050d0de614b829514cd09465e2842b1759006600c889f06f21fb4451423d84a208f235dc5830d7535d66e88d068753385c7cd8fa51cb63e8c6e08d7507520ffa757c2951a0d238614a88e09d1f009c22483669ba30a5479a4dadab0a177a131c5571911028e01e8ce71dce37447578edb1b5a3cc42f18e8f005604cc1d4853d014508ae115826311e13c367b38e1705963c327acc13f288d3cc67728dad080a3b6a781ce091e620b2c7814db98b321674b11403d807e00f401c8db89eab4acc0fe824123d217fa6f8c2410545351e015802f0052351a6f6d45b25b637b25dac03f17691e963d28de5025e37c27a9cea714613d467a7804d1a0e0ac42dd820f0bb6594c18b4f4fab8a10acb0c4e9f87365a3a6a2ce9f019203146ad402d805600b40148d449e870a5458d4f37864217fa799d547235241a278ec41b07763c22727cffd2e3e0d4a6f4cde91b59032e28d915e816f38f472340b5819601d405b80b49c7b38f42eb8e4e9b2b3a8c2eb8ef290bf217c67349c58076365246ac2951389217e83e908710be2352784c5cf083e106c1e9839a9b2f07342e891be99cf365c6fc45e399ce178a70ec31b0bfd339e0648ce69b47368c7844d659aca07046f6c51d0bfd368e1d583b31ea5365e6f785d71c01217e212885f0bae38721b1c363072d1eee3dd868b253d235683e88d51c8d365601e80391b2d354e6d18c3c9a9f4acc0fe95cf28b5352601d8d948dbf01140fb806a83d335246a98efd1a9d016678e8de51be238046f58ded03d204bc1d980590dbe3bf278ec0c31b25366e01c8d9a851b087c19d828c9e374b5c177489f885a10ac44f4d9580723652297cd07085a10ac61095a918450916122852e9c7f41f40f487510ced1e96099812d1c7d1d463d28750820304047044db3808236ca789c0bd1d1201040354f099ebe0ebc7a74f01a24619a277ec2f3060d04067988e5502023c62759c1fd04060bba74fcd51018e3a7a749c86720a13a267498e889d4f10b42158a2a9d27031c0618d429d13356c05f8dac9c3b3a7c7538e3d076623526f4ce4702ce3b92498c33f0305178e94e89311b7917862f185690bc12f7e2db96251b9e2f7a6eac3c306ba0edc2af83989b430ae415d887f11260d9a6ccd17b0c024a8a537c297052a29ba6c7c29514d9361e1e48cbf20d204542b34d3d825e37a2444c5cd2ab908862e49493111102061108081050d02a6054833f1971341e58d8d3d1641339e0608dac995f076c82e82ec92ef01144bb4bb5807236624d0c0e1023102dea0680b692ef21fc013819305d904d609a812d1c91200e14b8295100524f628e85810bf652ac175493781a23a5a489c17d21c122be9ec93e3078a1202092c627098612ec092485f9c022354727482f8b5e516412c46ef805e1bba3e3c2dd070d0b7e16f85fe83d300f401c8da083cb1f1c0f481f103ca3c720f4c7c71e2607a479947c783ce07cc0f78f1a8f4b07a40f98e888ea33a4c0f38eb287db021c1f647498b96557443b400184ca0002398c1ab230d0ff662e8be9164e57b45d34005874a0ff4002470188ca0fa40ae898088bf0fa422f43ff880a)))) (q (q (ReplayFast.packedGroup 6 0x4cec23683ff00fa02cc0798824816717fc834854a80ff173c67f93b700fe02cca8985b08167173c78e807f0166160c00f970121ee38220f2c1e50bc60f14398c1ab087d0ffe2e793b683cb006434b86670dbe11b42f183c50032173c266800707fe3d6478086190c3a0cfc19e817f08b60fdc21f8cff00c2013c07a85ff2dce054c0f2839110fe3cca0f2c2a30f4a07744e281e505463b0c74c8297052a29e46aa8da70ab21eea36fd33b00311a5e23b8e548bc700641ea852f8b9e107c0bf8664899b05d433243ffa95e0f5e93e85cf083e0f5c04b4091898a0f54b804019803208dc0484263825e098a09fc6671d3e0cca054c17d2455024600380190356517c3338091013202a422d84cc815305d4ac64091800e00640d5809913ae199c048813f098a0f041ff852e8123006433384e9003206ac33280070c32187439880a9035646b44eb82ab28be538c708917f0bc60242297c1ab28be461c04c8337099b13a46f743ff827e187430c893d2665076e82e81db05d50bc62a994c7033641a200cc00729fa10d433384c30982186400382f120ee0ffc97e845b1d76116c23b8471086a3b0c2eb90f907b2160c4538f7d00a6013c155801888b70c7419943ff88ee3e1a178c43509861864003845b07fe4bf4a2382f11d75119621a8eba85e310d4232833f06c63b0c7b082f12a65119621a82a31a0e0a547b08f3e87ff116c21a861d0c32001c33281cd0b12161c2e8824f1f0e11b423a83670bfe0ffc75d82a31a0e0a5474c43ff800e0a8c0e6824f086a461c06681890276013c0a9889710fe065c6ba8f0d06f20ffa22dc667000e0ccc18e8667000e0cdc19982b70cca161c8c043a990fe0ba202cc0b91c49001e00381ab259201621accf59030507d602a8051098906360d7802680b307d40a280070356275c1d482a9281a063402c82390cca4324a0288a5098a0f1430c822906b221521d4c0591b4607d21b1cea71ea610a451e41f5800e06ac38281f484c70bcc00041f5800e016433386190356461c2748df313ae08e433294e31b7a0f549db826321ee05fc0fa426388365a3ca028f5e847317441548a6680b301648b08007047108f628c8cd1198233246568cbd194e124c1798bba8473161c22d4237828a4b3a0fac5c92a3a551c0e6944928c2107a0f4c03b17690246673809110be119476b8e9d0bae3b4a05cc3c12a3102a62e8865b0b9e569a051c2b905d5016600381ab2592001c051940d0ba2199407a90f110aa275c30c80591bba02a405c82492bb902e600386670c3a1aec27480b914f9058e2cb8c848147001c0d587050146173c891942f276d028e00388550cce187430c80a30cb601646ee81ab13ae0aa42748a7d01521aec05cc2eb0bfa133a054c23b099a02a2051c00703561c144eb8855230e187430c81cd049e3d64ad391ad0cce13a40e682a903ba07948bf8ee7014502de1249094815356e46f640919b2a3b8a02cc3c12b0e0ddc896835f0475001e003807700b2186404884751bba199c30e847708da22bca0193312592577c03080d5099650542ff80f50152196c19093b702b6503411e82ef1e6602e475d40a9839a1994891824f292e065c74740598986024423b846d000e093411f825300b1023e2c38a7d0cc9016603b86670c3a500c99895df1eae3a7c26582eb10fe511c2fd946f0b26196c0c14007812211b4003906923b6186426195470336016436f81f7053e075a02cc059012211b400390690c32551c0cd84751bba199c261861d0b925c148ed851908ee13442558255275607d4999922300d64b5c0548c450312073413f80df084a0ab4a9980b680b30244236800720d21864aa3819b2e0a476c28c8059049208e40fb836310ee553c9ce40598122001c28c84c308da4ccc83486192a8e066ca8e84751bba199c30e82ad2e0a11dc268845704523d5c16183272b72073497e87a5188a351c2559087011e109421a870519760fdc1c88061017a352444b81d704c202dca96952b00b21a3433b929f1b6a0ebc6d540b7816e143c3a090130cd60c4c31c8a26816f296452b800f1441023e6a38d4519ce41f402c8677007602da02cc6931c75001e0488477000e098c30c861d05d20aec092805905de058c7d284c309823acc6d9922305863ecc23a8229283a3c4c26582370cb6060c0ad806d0f4a27146a3907d1c7e1d4433e86830dc207a4abe808e84c70244003916308da11d430c80591a9e00343328c930bfe199c26184c11bba11dca0e82f1064203d4784824f04c60cfc14f829d10c1098e1d480b99a0e14bc6228f4f187a0134b6895a904c5016604880071ef6299c3328c9304aa11b42ff81970cce187426084750c32377423b84d108ae12ac622832101ea4bf402c82c3036a32bc34b940d017210941568f9a8d2f056c1a0821b00fa1fb205ccd451a8e05fc784824f1c790166190943e800f024411486970482092411c86430986187430c8fb308ea11dc6a3846d08ae50747ab82c305d617ec7d293331eba174432d85cf1bfe02e474487a51cf238fc34986b3000e01646fc4f5d88ee187417585fb0996164a34bc09108da3d7430c84c11eee199434b8cff086a4bf4a1046978122190c7ae846d1eee199426184c108ea4864622861d0c320c9c161847709a2115c11484ab23024cccadc82ad05760ae435d92fd0d2e) (ReplayFast.packedGroup 6 0x11342ff80f512791f9e65784bb0a4611343f38b2903122eec2674b29889a538cb8484cf114e163425e86190cd203d49238f332c9642223f3c44d0fce444432347e7a03e113465784bd0a46186433387e7099e538c2c4858d114e17fc07a924710a60b04594904c9107106c44e841f008e220a66fc2951eb532f625f963a8a47148c30f8cbd195e11345e8815503620b542ff4cbd8c3a148a65dc31d068532be80f8434992747f4a2b84a89777160c05c864715c1148e2918ff90b06538c0aa844d2e12191c45383308a47148c0bd8041097a18640a7844d203e3fe4a718879112a17fc25483990b122ca60cd854e8a47148c8c3804f02ea053c0a9844d1ff20554a71875b10f222542c888a70cd24ce40cb882f065d227620d8c9122cd148e29184bb046d148e25d94e31c22407c21a8ff90b1a16242c8858329c605542268153029e12f430c97090bfe14cc01388a7287e066c2a78287209a12a40be8ec91d5e148a447cd4302ba364a442cea91b6e03040004855a59202ca3edc7db0d765ae2398c731146a13845264819a3a2561a291cf4f187a148c77f43e387c63f9c6c683e51f9d1f7e85690b308b11f6e35d82590b16106236fc51b0a3216342c3967c87d31b7c40c43e387d236141f18d8887d30f9c1f48fc88f8b15fc2c282848dbf32bc6e946b3852a0a5c539429f81be32ea14ec29f053a01aa025c2ef00960ba20efd2d703be0ae417345e9a87e0b040ce82568b630c841a24483890637e22b3d3410bbd147e28f8ef48a9703448e5451f9ac60fa476c40699ee62272003c069000e19742c387df000e19740348589028a101687c92ce87ff101477842398bd2223c442422f86660cc412682ea80d301a411781ab259108be003806923f6415c32e84c1049e15fc2c4858700ee03d411792c908ea11b4a01966900c23a3c1b3887f230633ac2b3422f800e32f20f4cef31ac238020f1ce511df2059c6db405980b237720eec155066106c63ed8330832354a43d140698362001c32e858700d206440f495c32322415c05d920d0c3e15fc64986df23f6093c0f181dd054613246a494390b62152c1ff870110aa1f14339897e83d3001c82b8435000e064430f919103ba0a8c00c80072631078e30f83c123fa561c16b853483bb001c32e81b100d2064418486df035608e20c8c00700d206c4330922323220d04054c1751d890246b2985dc80d31b7c003919119ce01a203fc5990b36262a034cd5b03621b7c003865d0b0e15fc8fd9057049e464433089d7035610d48c380a9285e07a466f8647296e13241d785ff2b72570c2aa83c90c3e159c15681dd005a05943d2851f01223b9c034829700fd024636f81ab230e001c82b84351a8a06c4161919123f63ba4594804d1a0e08bc14a83130dd21b3c3ac909f0122078c0c896010d662eec217867699bf1b7c0d5918713ae356c0d880070cba162c2bf91fb0666337c12c83c92385356e003831d0cc135662cc947f2d99353e0bf80ba9a933a64a9988d49a8f0f048fe80cb1c2106c600381b10dbe46446734cff82924462673d2f524da131266bce0f2a560574a96473189ca138c51644059dba10146d841b1800e198432e85870b1615fc8fd8731079203d467f8cd70c920c7419782590402159c0d882c12cd1335e66b800719cd33fe003865d0afe191c66b8ce78cc229f47624cdf800e415c3a5c43500311cc6003865d0b1615fc33087310c92188c18e814b0e960cba398c6df09d2001c66b86df20ae10d43988ae099af001c98848039ed64a4a36fc0070cba161c33091910dbe200c65e846d241a0d02117c04d1a0e0c4437486c30eb208bc04848038dbe001c32e858701ea415c2c491fb049e4644330817519ae111c0a9918121f20ae423a8e7f00a6013c154823910063a6266bc0070cc20cf436f865d0b0e03d4260858923f6111c8ff918121f2116c53c82d508ea486466f46df800e1b7c32e858701ea198465e846d0bfe332619091b48dbf001c330817520ae32f426891ff14fa10d436f8eba997b3e1432e4cbba7de01aa657c3e707c63562656c87f05d910761e083b726ba1072224c85d01ea44b40d8844890ef3bd493d8876988b358c77a83e71dd12eee5908cd717b52ed6964824d242e4b4a570cef50ce649ec4c08847130929e62c5857f04b23ddca1f40019d5236dc4128e5100023a524e2c2bd004d24f603b831f02b521de7738ee890c30184964485f80c20c3242ac15d0a95209675a8e5105e63a523d7c12d0266395a3a8c21704b11d061798f748e630f0489784c48dbf0cf419f8f4f1a0e013441b8251052a1a5e17e94ba8bc707fc8f445b19ada36442eb8d8a8a97382c71c85d71c650b8e171862287ff3fa47b185d71fe10ebe2ff87af0c45079614a947a82033b8c6fc8d5b0e023b4a067c0cf006902ce93d8ef481233404570407f9e06040200cd06b1d51001e00c8237000d006600386970031001e03f83c50e62199c0f28189012211d4236807f078a4f6491580190b9e0fdc00386190c3a1e94332845b016610fc99080d1068209848438d491aaa369c75c8ec3075e1eea059d0f10642488c15185ff022a3594727409180fe0f1436f873080ff079400c85cf000e02cc33381ab01221864033866500fe4edc03e91cb04fe551c2a5955480ff43c403f40b383ca00642e784c10cca)) (q (ReplayFast.packedGroup 6 0x183c3088bb680cf358c6d9806702aa055cb1892eb28f219342bf859529fa117c6f989b7134e26c44cf89851246242431684430c1e16dc14b85110c0e0db427d86510fbe1e6c3cc8555279e1d3c3ba854f20160ab4313908312a20c2c184906688bf04247f98e0b08be2b72705c2971d3138264a894d912c5117e56889d528e22a62033ce091b6651e46b1963125d619342bf8e0129fa37cc0739413028604240338ccf1fe60dfc74c845f02a6538c43f862705ce4f148418553072e554caca445f868a3e3472c8d711f1e117c7c44e099b66358cb1892eb1c024fe4a7e8df29c0325d44db898507ba248a67fc7f119fd37fe1db968a9bf3392c76e848f1dd537be158959c9ba710b42698e049b6b2874511836d14311c9e39385069b6719a47624dab983e13dc80841cf8b3216dc0e74da389b630e26a2cd451de930f661e8ef49b43180c4cf4d998b7a36562d381ce9b2713945ed4d91956a13944914d8bab6a31c26c2c463188535be809866b1cd50406185810099ff3bac77885031dc51fc667f87f0886f019c21b4d63992e3afa6adc217004d351e0f890fa992f325c7604d459dde141477447f18fe23bb261ecc3d1df133fe27f85011dc1332e0d794b0992f13fc75e4c3d89fe3bba5ddcbef084e2f82041c44d01052ed693e95b094ef02646af48f59886022456e422d859608b454047518582016c3a848db904e29da449c8c511b60db445148678cce574240cc041008e106a3e3c60d192d1c96433841e8a87199c32f453985f657b225fc4dd24650dde2d284d9084e347a16dc611141d0a763c98a0e848318145b84205a2b62f1a101cc0b168214545e241dbab2e2f6a080c30900d500f617e88f4806b0074af54001806a2ed400084bd0202145c28c91332e1e00f43218fb3203e06b41b4851719963ff461e4101806a12ec2c680b989d23fe201ecd33035a0da428b8519097a12fc0679133192233f461e4035807a407c05c84e7007a407c00084bf097a02e432180cf0c8a00f45da8101083637c41518047072a0e3c196803500c20ddc29c93d48203174c1ea8271276d00f625d803d017200040808667232250b43234101817212fc3e384bd007a00047d98bb52cd6076c30c820306560904896837f040a45fc7738100840b5c245dd42038406081416d9338840b02e41018001176a3ecc01e84bf0f8e59ac0ed861d05d617f420982bb0a862252101d5c7065d076e40c8cfe807b000405c8643007a188c1018d8a807b12f405c86430c8a000499c803d232247ec3308df1054644cc18d832d1a8e14e201ec0b926725c2400084bf097a190c3228fb3007a076c19494b7057651bc1518d9110a60e642e6949283b73b4418d8893065d00f605c93392e121134000966b0c3e081425f84bd0c86033c3e386451f662ed414e94b71a460ae415d82a302a6098413791431cfe561c39281db007a356c11c8ee91a8a307c81c8ac2853b5c2422680010aaa12fc25e80b90c863ecc5da828f1eaa05541978d47053a485c7748c3d0b2e3d426a2c42f1ac6380c74a8eb51b6e079c09987ba819f010406740b9897602e267fc673260a02cc4c240b98eae02e2632c38f004d2eee14e83429653055419940b9897602e243bce1d066102e605c887709d22ca243bc23701720004b358cff176a13a443b40b9976a0004b358bbb281a19a47d9823701712eee000926d177619a43e38df105461874274875b0cd2196c19e80b706620bac2fe85431a452eee000926d260659ac5da87c70171006600c8bbb08563092570c26918c902e62748ae101723fe265ec599216e4d4a5dad41d000109be137827b0b252a2e8788332927b1664a3f935291270a741a345238b6e16d453140018a463614000889317a2525466a489380024f1cb8e818f19a9000625d8000803310b45dd40018a4600040a4801907924bfc0c7818902e203d42748c930c8a113499c815502a612a4449805b0a720964969858b033a085444c4893a67211340308d93082614e444992d28a8b482431c4413857a0ae419740839b4257f2000c0830002006430c829f82fa3b420f1c0d10e09016eadc943e8003006425d83c90a46000427494fd192611342658645047e2ed4a4584a88003148c041801909760f2400084e9086a11340a7815309964ce432284a91926104c545805a8003006430f85232882020c30c84bf079235143d281651da205fc06f8d6f0001020e00c84bb0a46364449e84e9003e021403e80830c8a164c65e844d2e12186425f83c909521514a2e8399053e553c0f188d51d51364e99c95b923d1364607a95c702b5362632184e8803300646c484bf089a063c03083ae9b1b05940c440199b12006438280611b1711341d74d898a46361632196f49aeb28242788a169adb0ab4189810e9ac30a541344d5b9dce3ee26a4d1ad03c51f9e39887e683bf48a40ef4d4383ee4322675c59f1b312b5e27a8ad687bb166c1ee4ce78b3258fa4d0c12d264d0e2609689a086df0f4c1b7420184020e22623c3bf06ed113e1e9844e8e37166c9b045758b765522019c3c5006508c62ba82308b7f16fc38d463b8c0a18ea5ddcc610852310a453c97112ea13544bd47e7921e242426a89048a4712ec11b85230fce311c5dd94e329fa500c1298647089a133c4538caf94fa3b425ddc7e70a4653f45949161127b) (q (ReplayFast.packedGroup 6 0x29d4b6d8af10412181c196883f1679216e61483dd1595175630785b721561e5c80983148b7f0e142df41118222237c8d3805b09ce47bc8f18bfd17b630345f4804d0b365c1c85e81690f361cf4ac0962516220b362aa91ea8223237c0888bc7059a596456e820d052e456c37486c32a6a310a166c8df02222f1c159805b16fa0bf41a58b43178e2df417e82b3025631fc8d384e718c247bc70e91e301ee2ca464591b90dd21b9c3ac86d32d261e0c166965d190d044646f811108be469c27396590b6e42ac3cd879f0e3a19c42ea885b2a7e2b44a9f8ad9158613dc1c286331569216e22388891a46133a2ead59506a1044646f8a7900b6469c27385b723de38741b491e301ee06b459491a70222117c855879720261754916885a8223117c855879f0ce204445db903516e90446855879b0e3a469c130811118ea2db427b83850c662d92088d0ab0f3e19c4a9f87990db21b4c5bc8bc305620bf4b7d9261284e0b340889654965317348c080e92352154a53cc45f0b6e42ac3cb879f202619c44728aff206a2bc2360c2b30c1649dc36086d091cb45ac3bd8b4c91bf237c6068c8d178e0acc6c28ed691bf237c5fe8c0b0b6e183c85587970cd6364c9a948df91be31f430790ad0f2e404c9168bc491bf16647778797202616dc22f93890bd60c4a42dcbb710b62e9a42ac8792301090630182408e97180c3008c6c8bdf2e345888b59222a05a22ebcf01288517569168bc289072f1464482691681093618a824c88df182c6f74449855a0c421acc61705661dd2155c783191509c69ef8656849b48b457f42038dda1e449a9405b800e016a067c26f0685024e1988333057206bc175405b80b626dc4d3860f0126267c2db8155046e25d42f78b291369024e02d89b70b6e11243e2405b8406016c46f8093019e06ac4eb82a9055609342d782710c8d09360d5823710a9033e04981550406016c26091ff26425a94067933b01664b543398c33188631046d58bda819f080c2609321012647fc0aa805b09a23ba477c83592aa6080c26084c302aa016c23780cf049911be261944686b3315c6e58599003216dc45e85e52d31024e46f815302aa080c02d86190cd211bc0d589d7046e0aa415585af042a553c900827129c650949759449012647ac3a581e9090657146e585d50032373c63a4271899609bc138835888df186446f815302aa080c02d84c11dc2139c049846f0e96239477f832e8407080c11b8a790bae26dc4d3860f082617be2db8c75215a25443cb90130ed2248ca5b832d0c3a012a2ebc05b0bde175c77c474b9abe190c76045ef94f2080c11b81ab00b6175c96480b303561c1446f815509a213242f7955302aa3c2a2f7c1ab0e0a1d2c6e585550bfe0ab477480190b6e3bcc18987630dda431c3cf8d01215652dc2f7860f1e9e11a463445d794f2080c0d5805b0c32361c11b92c90e0a35440f485d70905361e0d5805b0c861c147b08ec294f3080c53c89b7134e267c4da85b70c1e2ca62cc8603271129e63348203046e06ac02d885589d22152101c20314f211263ea84c102aa47fc770815309ce237c30c846f0892380253cc203136e16dc3e2c9b5136e269c307815512ea404445e94d31d1d104e0aa8974849b0d0c0c14203849a47fc126805b1d8a2ca40aa805b049a3b14198820328823c0a101c331049a016c10180b3088e43e4a018d228407093402d8f0908da1344198814f11be0ebc6c395b9055a29e41018215232e096420987c502fe581a785c3431da10ebe3118309075d237e09588df10f13c26198823f04a63d6403b847508da053c265940327924cc42c981830686553c14085cd29ba093c73f424d82aa19a477084c10c3209343348643065e3bfc781c2dd1db93bfe42e84471f0656e4853424d8cd2016c8b08ee10c8611bc1268d5f11cb054c99d8449116a234427b88e4849b09348538f82889311247c14ef39ffe412c1898bfd181a42f45f44eefa15a53143078bb69dbb43e42c6918084073b5c1018c8c9daf166431c87851ffe412c1898c0d298a2e32732d1df26a5372e5fe8edd1819016e0ba805b0c3e18748c381ab009e01842238879075e3e5202dc17500b51eeea7582fd261900e601c87ba905f372c7b88f4b1cca3ca4131c0c104c516462c388630845016e0039187019a3ecc02d813b035602f40278590814f424405345918c46111c43c85ff02ca3734209c447210a066c76b405b82aa461c3348fb30356013c7778643029e054c43c84472302133c450805b0b2220bc2094eefa30e19a40d58ee189ce58c276ec4f717d13b5e0a9814f114211d473f4dcd9e9a399c6e68f7504c63caa689cd13191539162c185892a4d122624684891c893b4e75184ff1d4937ee09a8dfa9c2b02fc6db4cdd8bf233740d6422d845a3cd216fcf7b05be095223ec5fb0bf211f2116cd711eca40f470a822d1e15217e68e8ccf10be10fa75cc51701e93a7674e8eee9d673ee42828fc08d63193433440dd81ba1ac274ecef90a063ba274ac42d1c593a3e4db89a709ee264a73cc0e700d139ae5698c7f14b613e46304d019a022ad26c5d46b1b15395e2aa85e09cab183c71fc61112c138f61ea84349c77174c7144e3989ba135c59a4e1d888e11fa708cb73095a2dda5efc55717bd382e5de84ad17650a1e2c282869b67501c03b916288bf) (ReplayFast.packedGroup 6 0x136ca3c8bd71562168c6154b3f9c624ff47714b3d9f3e3f92590c4db09ae309a55fc42b085a3072555c42b1c0924fe25591ef1c3a478c0838fd5091e39ba393c4d7095a1c9a49ec7590e3a0e1484d8407081a0f3ca184863852624f2393c7271045066eac993a70b9e19949b6817f2dce4edc43183b903362aaa47ad3a726da0cc42e78665029e36cc0bf81752dce4edc1dc9499199e4c848d982551be650fc9cd48e58c5a1714105900491bf135c26d8b60866b135c26d8c30844f03fc3058e068337172caae94fd066a0f540bf8175276e108c66783912366225c6f984e92302089c0cd96f891af333c7ec466d98c62dbc6128ac70cda313a451d46d1f7d22469e99093213921d60e482af05fa53d242ac3dd158120e656483dd184d20de55f83dd18351ece30787b321791f162d5855f23e11ece23787968eab594cac045639b023f040ae8e2683a3158c0e8943283a7074c2b1854e83cb083c0f246c1aa3e35aa33dc2b3245a19ec17c46298b9605a22f7c3690bbb15546ee45398b9a07542a944838e7a1b3c10782952b02496c1fd947a882706e477b43fd8f2e19ac9ab424d8c065a7a088c6030c022fda048c11100b60244209936d12c609344d99123067e358449d424d8b9e564c126893a8123055402d809112ea044402d8993134e26cca06893b2dd6258a048c05b12ea04442e48091067e24ec12691fb0cce0442126c8e7136902460e6811080b70554088848326da1774241811100b602445fe8c7b176e199ca0686250a722ce2048c1110bba120c02d8667281a18a43108625086a155417d83fd012205a45c68b110bde01340e48295296e0a8c78c409181221e0c3aa9013049902463608b3f178630fc8b582950b3610a4048474b8ece3f822eec4830f6604422b9c3fb0bb914be832848089070554088805b0a5e50343a58c0b168215cc14a859709065bdc642474ba81a21543a588390f8a20dc37687910bee216e6b08c6e90ab2fd4588860309c616ec14a96cd256221263c885550ce21dba41ccaff16724034597474b8b325bdc3a586350f0a412c41b8aff1672566c5974837a2d61f165d884e3119d058e0b185748edf55bc1a6452f822214bc620859b0ae51c1ea8685d88ae72f14605940d16820a54107916b09061ba42e485748a5f04442b9870717b613944488447281a348c58882950b7624f4212852f00991c1e2b98599088e1c1c18986ed0f2218e426884e521f2228c6914707855a0acc43a88548ae704442b9870718162dec5e28c7101fe182ca068b4105fa3412383c70716b22e345fa85991b06138c07f863b85fa18ea383c2410e0e2dd45b8959b16991c1ea0682412d9a1e1482588e50d7915ce02d857302211b062dd85b5167d15ce2b98331281a111c26890f91dba11fc0a7858320ee05049368e990bd256522b9d40d0ae62dec4678af08ae750342b98b410d7b4bcc57f45738ae6302c8b48b8c8ae715cc41b859b188104460aa81108bab3824491411182221af44ba8111136e269c2ea860f215a1e7c33886c12a7e248a360c60f215a1e5c809879b0e7a16dc8b085af284a596419684d1130a258c2cd904922d6082449d93512a9e1b0236ac9931a725c1a35ec11112ea25444db85b7134e183c63a45d5822226d44db89a70c1e16dc2cc87c51b424e22234d21f26ce42e222fcab51b22466a1bfc4e723dd08167d48e5f091a3eba088c1550221076e5cd8429174d04461028c0d17fa183c02d811115520a5c2ce8b8d0ee255d43ef4111840a303446f811117fa45842d7845f065a2f6c0ed82151112553c0b48be9009a5c1a0edcc0d171a53143cd873d17b6166c5fa8b1106860a547f08f350aaa4bd491f837f03b63e2222fc205181a04445fa8b59171a531468c9276840b117c63f811111be016c10242ab91ae1dba102cc430b360aac56e88f5041a0a5c11986bd20960812155cc7318861384221812b0b5e0aac1968bc70c2e11a410a88892a9e20fc6308019190e344c1e68607127d11a65e382b30c5e2d0c1a18311052a0d2c68486e704d20bec3ba8c8b0c0e4d7c64342ab8b5e31cc62184e1088604ac5be860b01fe1754312862108d20bec2aa87071072341436a8b430e9e0854858954f190e31842af82aa8bab2df42d78c430b3604acaac857316860854aa784350032385c3218e308ae752fcaba96d088bf044446f85d50ae630cc2cd83dd15a245842d782152a9e3144214845f065a222441f8c7b17be31e222fcc6916ea0ac422f8bb724f215e22b9c5d50222237c424885b0886183c2db90ad0f361e5c3cf90130ce254fc54c8ab505660c642708573041215ec30383530a2e16ac715954f1a01212630785d50222237c8b085af042a553c2db8849284a0cb441f84d121561e6c360c8890eb21c4c30786c108862c8459e84292e0e16846414b3d9aa61e0c61f4889a84a1c2444484c71a452c865d38c5b0566181c2b946c19852313436084f714f3173435f48498b5e458410a954f0b6e183c8558a790f361e643cb85cd0e121b6442481c516422d945b684f70d7d2c86237915917611afe2cd86be94f316dc30790ab0f2e29e423786c094f32de45b295c52e0e2db2360cc29189a31bc214970688df110c23745d58b6e175459c820f20922eda2eac60f0b6e18bc08888df0baa2cbc5908aff08860f7415986c12092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d44a1f810702e205f472288df1d922b347a74037833611340678171006e3ecc2514037819e05c4b328175023e066c22680b50cd24f0498b84e70c86524464984a30c3a18648e680371bda08b2067c1550996066c05a8253033a17a431f970910f2033c75b419d833602d458d9709097a186443c9339164211340be84a902aa053c8d480cb05820d0c0ce960d2bf20e62590c2531d6d2c6e1298155029e066c22680b52e1221e499c84a3235205ec0be828311e917a605a866884a702d48e7411f83365c2408f800110f24ce405a814f02aa0b04a1f86690c7e5334a7e411f833602d43348155089a128c08f970910f2190c31f94fd25924ce406a85e8847f08fc129859295e7009c4378fcc95df2064632841a927b085449e825895d70474186493f8b5e53f209ac1351bf604c46f2493da49e423c14147038e06096247ac3431d6d20e67b38e5b1e7220e46e048e99b7e39641318f1e83bb45840ee483984c63c823adc4271d7502d60cd80b5054f199c891817d089a59ccb40411b888a583c25040b58cce02d2086c107277e128a085c10d02164a3408d40b5833602d40be875b054e13a2113c5031d7502d6153822727f2066c41c80b5067a11347fc814f253612a41dd86191e66413205ad40d039a060cad380b500c637cc0009188907313240aa814f253612a41dd861901963ccc1cc42a783361114b3987b7023e041c2a394230b920a9c6ea8f32844f05d43338171044e066a2a3d4230a8e1eda113d67309d21d6a0cdc19b044e1a0404841dd843216bc5338f5f0b25066e113866703ba20e411388e9033610d47a78eba91d305d43a191231e9e3e2a46fc06119d921d60a584c49073016c1138681044e199c41c47f190ea1fc44274875884a33fc3218ec10a063af2427cee30c863aea425c435157e3ba241cc091044e20e40aa8331281a213c26e884a909f213c60188e11675213e21a88751f4613ac4278bee90eb2eec215884f91c22caa425c22702aa0cc441c8091086a48cc302878d0f161e143c7873d209619bc4258abf1d76143c255940d109e346c313855519cd213e60e88571649212e42784e90c0a18ac0aa8435281a212c6878d0d0a1e46041568fa3090e55ca425c84b0099213e0aa84351f420134a06884b8ef62c6a41cc227033723d40cd4837886a3e9a411c4dd1199089e0aa82268e5f137426b8bb28e5713746d1472789ba136c5cf4227844e0cc433486f99d8a1bd60ba8f94844f089c02d46bb8c2a1aea362c04f16911aee2e088748d1310b4362422782aa089c3448c050d762dda344c2270d122d5c5b185b709b60f742cd842d25221bec54384f115de16bc8b082152a9e2daa344c2270dea2f642cd842d0df62c3c37c8be709e21a2237cc3d52bfe0cbc1ea8bd92aa61c7caff83b9295e2a9ca488ffa8deb089c37a85b711c21c9c94884f10df2469c3368ba48df316dc4708727252213c415886f90e561cbc21a8c4b1dd203fc9fe8e328e570ac4321872b0e5f0f5439787c581fe4fea3a1cccf29351cbe41c95ff16591cae21a8c4b1d7603fc9fe8e168e4f109455f842d2aa62c7a37cc8e10b6e0ac413884f10df20f5463a93fb0c1a03fc63588390e122cb237cc435157e312c07f8b3e8deb089c26d8b21234e3074278803d17311aee3368bbe8d1300f45c545a389ce06c432543e189b60f82113c5a3044e45842d7868916d2136c2cd842d0dea2dcc708850f0e8a1d0c38e873d0e5256040c58af316fe0854aa787c516de1dfc5c04689a2c21be434491a7086a3d3c35d46f989da183c0b284d109b6237c427884b234e16dca678c0f16be3d3c575879b0f3e409c33884ab095e12c41a891ef1c3a0a6c14c91e3165219d45b3868b12791b166d6850a8d5342842b78ed48cdb0bf4a9e45a3844e1aa42d18be3085a136c37a86f917f5168e35482270d8a1bd42d183d50cda57fc470842d0df22cda2d1c01911c2168c2758c4f0df3208c256958e8b4700642d1850b1862313c59b87450b360f342dc871d0e7a58fc203877f0aaa0e048f58c768deb469c21a80190d77139c22391a722c224fc59e8ee31f664bfc8c384cf23021aec02783d9032e225a362c4db066a469c00c8c2509d616e45d0861705fa0d3c37b86f50de61be438e86d9202619bc93083190a1a123c2bd84068d5313b401e86a90d8a168c39383e117ad1c9e8d384e7086a01347f346c589b62e12354c4ed0c1e30243af423588562e52113c235044e469c46f868916ba38445468b69085a0a5c10686c48d13484c1f08b608b47208c25688e887c313b45f68c0e846b089c1fb832f234e08d42d1866d07c2208c25680ff0e5e1ca435487432512339428743e18256469c1f08bfb0b56238459b8c590e3d19b611a8be31862238441184ad16461ca4aa987432d6d168e0b284ed007a3b0494193fd1aee38640b9813b1b86397464c944a846b136c26b833517ae183c3444227844e168c11a8b5516de2a0c1ee8b5e8b470cbc77088de846b08d4546846916d108d627590bd0f3a19bc7a7850a844f0cbc77085a3169a089c39384ed189e19b45f88ac7104600642d5820d046a1caa393c837189e00643934837969a484c41b8be4844f306c1138c24969b136c26b8c1a8b4713ac2d1842b066a1c9c6188469159d168e27590bd0f361e643ce86c30e5219bc411969109a2) (ReplayFast.packedGroup 6 0x3d216bc02f05ad12e6017893281e300bc07844a5805e4602074c02f01d1125e017859288fb00bc2ff44338b3258921fad4c515210f9e92086b0879325bc3c9895c878f43142ab88ad0eee214469b43718c1e4d6a1aace550ca10bae32891050c1e26aa08dc1cd2246046a172c5cf0e490b8e0178f3682ef0ed40bb42838f265a820a8c32502a109d64bb94dc84df36bc776409781325284030809684b30f54ab3424ba15a5b7c71f423da86626aa117d4c5141107fe017824904dd07d60e691231fb5029e85a954a812f4cc404b80990506007405341d9a66224f4a9941d3a15643543088966837b00bc2649246835b092ca504011802246320a5c5c51121051627a8ece80cb0f9c0324137825253b2072c2fb0bd100ce0978032818f16ec84b40758b9a074a005c2b7001501b6192874880cb031c219403383ce3bf2017c0650066013c8c3802e80cb00cc2528047008601d40a24033964600be66193c3005e0004003803300ca473c3114065995200ba019c02f00ea146428d861d0296187c03288f3000243dc0368033194e1f72036d4990c3e06f430e858f0b0209640d683690a2e23a2032c02f0c3e06f430e80750b1a145c28c851d0a36000403290f700da26e44228bd103b209d4a528c211a6501b60d6915519c5019630f81bd0c3a01d40d683690a2e33f44d8402f9986224c59b862700ea00bc23e92cf00ca1c8c072402f8b0e2cdc313802f18a6224c2c7862507ea160465282590c8619a422d8664805f2cdc312864309a2224c44080e70c4e155409b8075035a0da428b81f51d1213a4a00845703fe2614036802e83ff26c4b2f89b480db07ac681402f80ea1f4c3ea802f00da21920fad3cb28021f52072d3e701c906f60d683690bf2145c0ff82e11bd903960d685172b7a267a017c0e500ea06b4017867709721a0c6949455193505165a887ce826f04dc66640e5835a0eac1d68d28811f00dc0c4407580ea03948c38189009e21e203accc3035a0394047814500ea2c1c17283690b02163c28b8cd50c32507412c8e4e825719dc37f8370811f330c0478b4702564584a7e412b81ca05141e28001011e217443a85fb168e07d440f822e811f03940008145078a161c668808f0c8619740958581223607d443c412b825645842c385fb0a2e160428c851d0a362b4c88d85c703ea275c43a887d037a125a047c0e5000205142c6808f10f20104027859128bd023e072823d0c32187466885190a36000487b81450bf217ec915808f05d60b8c1e3813e85c7146428d80e5000243dc2c3858d02562b4c211804101a2207c07283c5066613a40da8ab6811f146428d80e5000243dc2c3858d011e04ac56984230082207c198423d99a205142c3865d02560394000858d047a016c43c84ed09e201042c888b0847b161c32e812b0a32146c072800121ee0f142c685fb15a6108c020854b01a2207c19881010c460bac6298c8e80eb14640728001028a0f142c392b5263e01d43ca41459986039411e83c9160e16340a285f905c60d5426743c9963608f21aac4771b1108f60728b2d06aa051407285190a3643dc1e4861d10f2010c022823c8793334407286df06aa016c2c3865d025613b4425435581ca2cb40a280e50b0e17ec28c851b21ee1b7c1aa8cc3168e33449158ad302561974332861d0c8629f422d82eb078f06d41e4435581ca146428d90f7028a0f1c30e835510c20f269f9823c878f03942c3865d165204aa0a2c0e50b1a187c1e48619078e051457592e509892bae8c68aea878f03942fd85170a320f1c07286190b0e19740958b29165b00046614b298dbe2b4c69f4b07a77e4f6a1e3c037197e55a2072cb29165a220459b862701ca1c8c1e38061087d03962fc940119225aec250805b01ca2d446288b07193d2cde596807b19852cb64498b2983121b1443c4b2390f20622449c58d0bf2133c66188930c862c8a592c4ed09e222c2449c8930c42189489891c4964733742744893998633740d685870a2e500427488930c86207c43c865d068a331209bc13719812c8617082589637500c9e54aeb846e050c3124acd80aa013c21f49a1927e193249ec0ed119523a667e8c9d06a5028e96b80a303ad226e94089a0837f299c12a8f5f20da06fa447c88f09b6137451a488f9462139452c486d911e36c23d7cead05e63a323a0cf2b0e82399a3a8ceb31f791bd628c83d524fd08b60008006806f08b468d8036833705c42514011ace6378c3db83bd002105460a88026806f1d4401b86f503351d460cd822d006e18841038aeb25351ac6a118dd50f6d047608e93cc8bd31ebc69e422d8d6217a401b819b0ea24f0498b86c5231a094c132886d0c4a16ac97f94950002561c0e1817504591d4601b819b0c4a1bd60008ec48d63066c01b85e90b5e099613286488bd300dc0cd82650bd200dc37a45e9806e32bc01b8ec487333d9472c82f31e3d0dee6dd893c8583398c6e48f6f1e4e098c7a342658002189208fc4c90945035606a9526821b047c0864253820e59cc085422790f25a2444d419d87ca0dea08fc4450215033e7b288e91e6902d678f8f3504ca36fa03ccebd044e3b0201bc0b50336113401b8ff90b0616242c680cf0d6201e400084a3020e05c40be917e819f066c01b814f1ff216342c1901f086a055422680b50d620cbc00093390946)) (q (ReplayFast.packedGroup 6 0x1e5c3358d8b0ec109060f290f117e908760f28bf517620adc193958b18e6545c52388c528e21b8c63441e59762079463994c50f2e404c10e916b165d08765d881e518e653143cb901322b62b2c3cd873d0b6e10345b894bd042a0874638832d04824d442e985cd18da313463785572a9630a210ecbb103ca087463942419762079463994c50f2e404c8ad8acb042a1e6c39e87590b6e10345b894bd065a49349a88c6d048231a41ea8889189a5a4c6374241881a2dc4462844d1a4507965d881e5148e0acc1208c69000e185c089834b0c4a0bec17b94750dad0d2e3338c7103ca291c5d8824118d2044c30b8007056652f4189867b23c21ba437381c50c021cf436c8c6d05ee15bc70682fb0ba231bc313834b0b6a155462690c70d162b2a120cbb105660c4c37687910482199c638917b26a631b4268856f0ba20d2c80f8c4c86971bb43c8917b18da1ba439e840d16e216e41a58555218e5484565434b881a2dc437486ed0e7a1e448bd8c6d247e2b2c90f8c288483203c0f2cbb10c5e52f412085550af22b2c106915b052e1ba4367873d069631c4333931520ae2cbc2b78c4d0b76079463685732bb115e62068b710e2a31c41a5d40d05932cbc2b795a918d909062068b71048231b41648acb0e2a31c42bc917a85930904636840d16e20b2415c8bb122b61bb43c8917b18e2199c98a8cd9165e551c42d42c997620acc395877d0c4e0bec1a582c88efb1554a068b2f176252f47f095e30ec91cae2c08006843b2134636872b043a291a06ac00101a91036161840d18e6267c01b877d148d103640582c30f42103452345798f0a412c2bc47a190221e8463848118cce31cc3becc090ef9202e405880f861e570a405c2c308191e8697887910ce240d45d8477da1aa48846378c4d04da2494634472ba97a1cac3c2863909a21e24376879f244253fc626901f18d1087610e8785209615e4639872ba9d62ec22bcd40d062a2cba164d40d165d087610e8241a81a15ba10ed4bd0c62231463982c90c6a18e459785e50bd6090426885790db2428445081b3057208745d89515033e31bc33481c50efa33bc2aa82fb0c451a2e1ea8e3a8adf2cbc5d896f710b512be2cb860d0aae1f7c99e8d36881b00dc4cf43f58b36552a167c1a1059d01c614b829514da01c455e940d052e0a545368071157a1744206865d089a0fd45518a91102219b45408d2301ea3fe426884af0c7e17a2257cabb1b721e52206c297139a2a44099811300e22af41fa840d0cce0ccc0c490e11c81103614b829514da01c48c88abc87eb0a5c14a8a6d00e243c455e4071852e01c45518525152101c614b8a9107ea1e7c338840d00e20f3c099440da06a2a021e7c2b70b0101c614b8ab5052e13b4607879d0cde01c420685091236135c26e83cf156110362068071181e1e5c3358485052e141474a9353079d10360388c0f0f3a19bc276860f090a0a5c28590271c5a246c26e83cfa34e2aea038cc0f0f3a19bc2768297155e10ac2868297155e10ac21a84ed05360a6414a8071013f05949c7407189e216dc405880f14da303c25884af0f3619d438e873d0d1601c4205840d0ade0e041c29625059a2ae2038c71d0b6e18b404f83cf00e2384c20395d915720e048f983528ad352dc151442f8c22181493886350ad242ac3cf867120690f1e279912082db16dc10692bf2a7d04ce6198133187621d458f816d16c61a04878866717b22e6446d8c3882db260c2e8866506762f645cc922d0dda412c3c886f102da1a043339353187105b6268872b284a54fc5594133826605b40aa8bd882db0f1c6194133986628bc0998ab318aa2b12001c0032d4d04ce619818902660f1c5ec4133986628bc27a8ec1064e2e6401e8b6280732b143cf86710f3a1abc3cb86a520261e84215842f09ea0c540b087d3069e05b40af8299026600e243cce911da121d643a8c391866260c318872b119d21d6333887490ef404c33588e290eb1a0461948658cce4992368c785209648b21e3cb99078e581455943c78c220acca5a94eb0f0a0f1c61c934313050f1ea7586f1078e509481a8b62878f13441e384e7184d0f1eb028ab3078e2d8ca7586d124ee260a1e3c2c30f2630e422b8611056608a419694c50f361e5c3cf874f0eb2404c338916b163e0d441a794b5042a222414d8303107e30dc1e38c3490c738ac3a2485d90ba24ba430c1890289217647c884b0a4a250a425c8f9125e0acc496884b0cce2504428c59923c1212e340893a908b4bd4990481f9cf238723e9c3510de61bc48098fff254111ce16c847308f91f3e26e8760846308c447247c59e0e47e210dc21b1ab507e60fc950a8f2b5b4c91647538abe16b48f847498b76218a392c2971b1d1c8e14a8e2e8cef166c33b46ff85621f1236fc58d069119de04485a926ce0fc2309cd5529423a622dfc2951655081e30985be81ab189416a85808023378c8c68207002100be01780d4847f00bc11f45ff805e4cd21d7c02f075d17ee01796888bf300bc66545e9805e57722e3c02f10ed164e0179246816f00bc05b4591805e568211dc02f047508860178220810300bc0404277805e09da2c7c02f19e5163601792148b0f00bc3a94387805e0e1a2c0c02f2671152e01794b08a3b00bcb34451b805e422228cc02f2a9d145e017920c882300bc20840f5805e) (ReplayFast.packedGroup 6 0x82c4b18951055e0bf435d868b136626c42af85ab232906361518874823b087408e818d031201b4788421d80da11340c689b724ca145c2ea418d823a01b40b7c6610b020c84211411d82ca08944db806d02aa11344ba898507ba248c2d7925d296e09940008621023a128a0a8c2fb297d01b633389b700da054442e815512ea14544b1415182a2264c33389b702de26cc30685bd058a42b43cd879f0e9e19c4a9f89230b5e4bac10a84d1031a079425789b1130a34e471a418d858a3b820a8c06d0122199c4db87d512c653143cf86712a7e248c2d78226829b02c419c814d064a05441c78e9282df173403680910cce26dc16281551dc225d44c280750b020f7449185af042a493444483db28221d4c96d406d8cce26dc03489850b6e182c4d384fb2dbe1e6c3ce871d0e7a1abc3b8806d12c6044c0b7809b031a26cc38485cd0d7e248c4c98f790b51063610e897500da087c33389b700d2182c4d384fb0b6e5b7c3cd871d0e7a1dc44c286d52bfe146449185ab26fa26c2036c0690cce26dc2db860b134e5b7c3cc86d900da2544935896280db0b144c2859b00d2199c4db85b70c16269cb6f879b0e7a24ec7f085551802264c10e897500da05643ea82310b96153c2a684a50a2e163c42d92c10a9611540c68922846326142cd80690cce26dc2db860b134e5b7c3cd873d1fc2155436184fb0c1e26cc9e785130b5648fc29a8923034208c210ec0690cce26dc2db860b134e5b7c3cd873d0d9e1e5c30782c5130a166c1ee89230b5e4e0410e846f12a21c3449d8c011fc2031c4c98555038a48fca1993ce8e1b199c4db860b134e183c03485b72dbe1e5c162898507ba248c2d79381043a11bc4a884fb0f361c7439e8771042a2224aff883f2529182e162898500d2199c4db858100da0f7449185af270208743058963298a1e6c3a7851512760854444883f136612bc4d8460b80da199c4db89510f76258a036c2c5130a166c0348667136e1f544ba810f057e0af44a8896329b21844a6289230f361e642d788330e3a1cf436c915900da57fc3848993136613f4aa5853d0c6501b64db8963298a1e6436c879b0e7a5364491821912760d246008123132601b44d942c58cce0b144ba89b70a4a258a162c2c502ca0ca4195896312a2248c11294d9136d0b1e8248962858b190c33389b700d21c3438896970f361c7439e89a70ee226dc4d3860f00d21c34b4b8797202618b42db84cf1fee110410e87f312ea0ca4195831d12a24fe44918d171c46182c14b8773058e0b123f9d1b90ed2254419689228ee316241ea8993130a34e42cd954b0c665c1c2aa83810a9a26ca388c5b70b020ab418f827112e91c3627d84fd134e407c4c945f1a0aa128a295c0f124390b6e25d8006835b199c0d6924c80d30b6c52c8a0f00d21c444ea89090a560794223888f26a61e147ff94c514b643c428b89e922d227ea295c9090fe617dc3c586d324ee27ec19380f502b2002a16dca0f0e2227540348219121216bc19588e32a4a079451881a110ca296ca62879b0f321d3c369852b24ee27ec4548a5680d301a42f8871113aa239452d8a2103ca0b6c38682b3141d1c36856879720261e6c4848a3109c216bc2db937b25721c344f482150a320c5c51e83630af616847158a568be301a40f288e514b616dc4848a2114b21dc467a87850be20a76825831280d3239452d8909144201a452c888f053901a638889d52cb2139ca378447103e01a475c8dda903f139c40f48e59442283cae186670da21dc652c88e512111c4614b871114424ed450747118e22296c2ce8297141e18443b894d911d20bec4fd87df0652145c2aa92230b0e189a474ca59121253143cb866b11cb223c9a947118e222964472854313d12396114826105461c4452c82970cce21d2388d0f113d218c4484888f26a61e3436187111461238e27396668787486491f83c30c324dda462c091121122b68d08874913700040d548759d52062443a8ea891270b7423e489180021312440c03710b921d60ba8f4c8d0f0b0c01b415d81da05c490e408d82ba1a1c04642cb81c24ba41659662900b20146ce485b84160a4c2ba481189ae484a407c0010c4d170629093b30c4d15062e081c90a81202e7388f8105e63cb20d6c5890cb900be0d6802e9007461409347d791361de23d0c4bb0efb03c41f3c3e70bc7471c3134537822a14dc6ee862705ae178a211c6672b850fae1b4945707d60f2c20cc423126e1062371c4a506420d04048817d2ce50896333822512124c544ba884b23f6258c6b089b28af3200c18842258cce23bc48441e5918a07945fa840d18e615bc10e8a47133e0cf401b822500b508760f28bf50ade087459781650af22b2c14881890dc61df41948b708efb2ec42bc82c3081a31cc2b7821d165e2b2c148820b055e0bf435d868b18de35cc63646e385463a62345d19322ee1f5a2bcc40d18e607945fa88650add15ce0c48e9a8adf08746388b2f1b16233a206c40d148e07940aa8bf4881b103410e8b2f0b8a15bc27d8c6904da31bc306829526b115be10e94cf165d1036614821d165e171462684fd013a0f34214834b88161c74b4e421d843a09046398b7117620bf417bd16d298908760f28bf5043a2b2c17b854318e633e45d842f7848231cc0f28bf518e2087456582b70b0205546348a4729fe))) (q (q (ReplayFast.packedGroup 6 0x175614680950fc20144027805300aa0cf419583290fca1ed43d494d927d5163e14680150026418a146c051009e063c1468015002654240ad428d851a05543d1428d82ca014402780410086014c02a8185051a4fac3da830d05fa3692146c04f02ca01440c280950fc2011c02080550652422ca4e843f1b79025614680950f46013c0288185002a004c02080431d9e056c18e9532851b02543d181910fca13d43ea4095851a1ed40c887e5298a1e5c33592f10f62404c3cd873d0b6e166402780131b2a21343d483190fb208242d6923f0372155404a957708b10a360aa87b883235c143ee8051009e063c146885d052a06443dc8d610f690646027805300a2063c14682a90082010c2c7833d0321163e028804f031e3a6a146c0450082174414680150026163c0ad45a38b8636522c7c041008624c22b2c5a52c8e18f2297c4bb0efa59ca28ac5b92c511066333852907d608b476243eb8cce189208ac44d02290ea607989c502b50d2e04e834a87330a8ca82887483bf077c1cc4361852a2172167ced31d410b26832841880b34db400dc5cf00b20b6c164801b0752026c2459057054e129442e82ad0a5d016602c82c9a62a0cfc78040598b9e006c1d4805901370a5404d405980b20ea400d859905922cc457d860119650b261d4801b05920ea400d845d0f161ca482b80590b1e2c0457b818b054e2bf202cc3a90036173c28a8295052e1594ac990572dee0b2402c859914e22ccc58e84d9085a4d4c3c687130e7a0fac2ee8cb080b30a5c14a858f14d22c0c02c82ad0562045457383612431016626a86030b32443c1048af7059e186402c458f8da21172164c59905922bfc3018cb28acb14541478565067e02c467b8d9721a256aa2b2c515052e0a5400d83a90b9e0b6c2b2858f14d247945818af7059f13649a9878d0f161cf43698cb10aaa189c91f912d05f60b3c573458f852a21742bcc5990da24d0a2b2c5cf0dc6199204dc5990c5e16ec10785650c6a179c2f585790622026c374873d0afa56041e590ae8acb083c2dd862f0f1a1e14367873d209651ecac085f301361094a9c451580360ea41a886f30a27404c335878888d30a5413395751a490ea600d84690a2a175c19f851308de006c2e7858f006e0ea48f2923f2432159483283d51ad10ea68d083a88b1f175c19f885c8a27173ca06801b0a262f2c582952f0f96083c1a886f70e7a15d441e8bce8a27006c2a5801b0566144ca06846f0c5e2cec59a8b450c2e110c28886070eea1b9c916454ba2d615068a9955a8a27173ca06848b08de001c00d80910a26145458282b30a5f00dc2e78665281a129499d8447057205fc268889727f65b9c8ee80f70a5d14562dd829506a21bdc379873d2026589c8b58b9e8a2725044b489bb041e0a542cb917d137e15d4374916a89f721fc23e448b959a2062237c5cf054e19721d4cb05276a29ea15ac39523e5069e1068203062d006e23485d7067e055400d83a9034e0a5421d82b50dee556a15ac2950b761cf4b138be0834f05540b480370586173c58b8af5106220b431584dd26a61e143c787910cde19c4a9f834f06a229ac17d830306020a6c8f28111162615543008ceb2cbe2c2421696b106d61e1c287867d24d2121c35a81a709160ad21d4c469003600dc2eb833f02aa0ea458b84dd26a61e343c8873d0ce20d3c17d846f0aaa32c4584446fa0ae189c153800687530a541d4843b89ba43949a943a9852a14ec5c981c903023044133855505cf48fc19982a303be3c52133c615052a441c2a090a10ae21d2a00dc155003625ea0c0d4cb2a1a20f2088d259000e189a00dc5d7067e055400d894710ba45a44ac401b8a26006c087c10f0971006e289846908de16642eb833f02aa217400d89710c7a1e343c8873d0ce213ea00dc29520ae0cfc00086190c3a10ec92c816903be04440c08023003603a41d441118c0604445c4923f03920a8c78a4181a0ae186492c81690876187400082950b76166419f85cf0c6e4ac43c685570d9e1cf4ac0842506de220c04d8181015a099c579887f153606cc173451388d216642eb833f02aa001c25789710c7a1e343c8873d0ce2217427dc29528fa15543b744af821e1292237c15509a24cec4534469a0ae0a9c04842238e0e14fa0cfc223033d0f6e2cd842d0eaa1dea1a5cc010eda07462dc83cd0852102a0e1c4fd0b8602741a541c18b3616ec14a8688834b1ba43cd92a081f31114251408d93b6280c488829707b6297c0d281892a1e298c234808d1d3239ec84689391aca07049b981c30aa20d940e8880f2892189a046c2a31fe644dc03a90771cfa37aca8395012cc2190c07f80f901f63a044368d4d011a3a0a234c875226e3a1a1edc18900d216ac4ed8297122228dc21684db01121b1c234861313da291419785d30b1a2b8c1e585230ced0b168099364852357fc39e8265ab022172118c3451d6d089603e9532843b0ab42c0411da45a1ab4811406d80da047446289a7043a25d4112895112c6185c93586d708de168c0f24225843a01b4a5b8923023a25d4048896322b61bb43cf95c3298a26da10ec11d012208744a88329026e089210ec06d043a197c4db896324ca53644914225823a23144d3806d043a197c4db84fb1cee258a10ec11d012201b449d821d2bca24d48d18348843b01b493289230522) (ReplayFast.packedGroup 6 0x240230cc5f3122223f4a6286190f3518d6480828f2c4d1866389874f0c3223dc10a942509a20cb42d796590a32241441f89011206242c1e691a48c3301a42f98911120216dc14b96270ec63ffca6288fc8c2724042d2863909b201a2305d4e321f2111c23e8085002517ce30580690be623dc2ea890f052e062430c82a30c26000474c46198baa062430580690be623dc48790f111fe0ccc47e82b32532069c48284d10976358a305c0690be623dc2ea890f0c1617ac0c480070c2643c447f8333192e069a309c29710ba0a8c16784d121cd182e00385f311ee175448791f90f1a1cf40348297208a0bec313855519c224022f9c0690baa243c2f9860b1152242c8bd87910ce21e3439e859f056e0c9cac5885d11fa060414a947d121a0d3428a855505f60444481460b8baa243c47d85f311fa181e8b483a88be723fc2ea890f120201a426c93530f0a412c91688fc8bbb35b42c045d7852a21d22ead36f00d10ea6878885c82df199c0b7401380260ea227dc01309f50536009814c8437004c10d42e580260b922dfc0130d21089e00982268107004c041410180260402033c01300cd163e0098cac8aa3004c73f44c580261eaa245c0131051002e009800a88a3004c691443980262282191c01306450e4e00983928837004c44b439580262252186c01310fd0a96009887c8527004ca144269802621ca12bc01310dd08e60098868812b004c3b540278026009a035c01300d501563d78e4280a7010c9b68a14808718c402188fc80a3004c8699259072a09fc0ea861909421144749404387aa285402184d109c643e45054043942a16641ea85cf00d219949a9843b0f1a0a5414b873d13be272419d8e29140a281c5088043085a59dc50940438b3209b4003826d00d24d0c3c587850f221ca48258671069e0bec9af804306260acc5068a111416013e0c58a068087486c2524017a81a0554333801b009e199c00d801700862cac2df8ae11759010e333801b002e014457c8b27008648b2028c295087631746b08ba6802f199c00d81cd067a0cfc00b85c914de013c02880530876152c595405398be239c593404f809e2fa2028caf911ce2eb2021c6ed20961e4437883510b7e00be26e9352802f199c00d81cd067a0cfc01b8413005e010c00b861d0c320b6c11b8f1b2a8d005e21a8016809f2fbc5858047852a10ea021c01b086a00dc0e6822d00860ae40ba8cff008b12942744043845a006c21a8037039a104c19f94c7076e01040ba8cfe808313a4252844705ba1202017cc5f17d22c9c5d394d718b5005e0ba807880270144021866700865c140288041008e2b3420d8013002e00bc3f588b7006e4c5447794b710d620d44438815052609a2017d7090026005c2b380432e1201142758007005d0116021970500a25c245668013002e013c02280530fde00dc98a842b296e0a9441d825710360a4c78c404380265c240218041008e2b3420d88d90b1e5c240208047159a106c45886c50ff1010e0208047159a106c02188bf002601040238acd08360154b84858f012a5c2418640958082011c566841b008a18642a886c51bbe22da02ac041008e2b3420d97090026005c2b3858f113e3faa021cacd008e010411c80172e12004c2b380552e122b340098017008e01140218567085600bc7eb861d0c320e14405855110f50146b848013002e159c02880950082011c566841b2e1210e4458842b0d8a3cc221cc041008e2b3420d97092e0a001c21c84eb10d622dc0aa940d110e11a441a4439ae12001c186c041008e2b3420d86c50ba900be56680470082010c215802f100902560288041008e2b3420d8013012a1faa02ac041008e2b3420d97090026163c46c84eb117d01460208047159a106cb84801700a222c445f8823117501465668047008219a411c401589ba3bd2009c48b008e010c00984a702ca01440278055030e10f421c8015098a0c3446844c589f213bc45a4439809e015421e805102ca061c02380430026129c2ea401582ca175a009c48b02ca2004b84805100aa131416d8055009e10e402180411bd2004c00a88aa8baf334c45f84f911b10e1e1c382e88bab011c0218edf1c9a3bb43fc913c8b1f005c5928566802b13d427e88b480270054009816502b63b0418e8ece8acf016c034430d82ca011c02096e700860254435939711610a362db856684f7165cb3b425da08e194212bc8711076072446941918ca61d8c6854095ae0a011c04a87f52e121fbc275838508563f5a04ac4f3101100be4038fd6802f0144027818f012a1f842c7819124ba06443da858f051a02543f08051009e011c02980550cce1f94a6285b70f321b6418693eb005e005c8f987dd02461eb446087d5012a1f840c885af0b1e0114020805524a2581c9ec85d30f863aea017c5af009e014c01783430552432a017c21504ae097413d802e861b163c1868191012a1f84028801500965964084430d83221ed404a87e100a2011c0228053061a1c54a5b87e50c361f5491f8551298a1f643ee879b0aae1cf49b587bc83231ed40c887e519f21ea22c7c58f0baa1ee404a87e100a2013c02980550f6a17743d4832d27d60bf42f98c090bad17ce1469705067e1f74af6885c8bbb1ed42c785d50f720a348ad86e90dda1b3c3cf85d72e0a0cfc3ee936310b9175e3da94c50fc9)) (q (ReplayFast.packedGroup 6 0x13bc275940d085a286c2418a050a1e54fc25283d50c2e121c4e582ad108238a45114489885a347a241c44f09b2174424195d311861d845f28aa517ee0f5471444838f1e19bc22784d9085a142c28784ef095a2872227c4850c62001ca06806912ea13949a9878b0db2113c223848316b249ac5c64483831201a424286310ba243842288b8d022639047258e49066601047268e29076e1222227c18903ca13a4a378ebf06660cc412f8c0706fa572a040c5d1003a148404042d3884e1dfc3a38506854f139c21c426989ce182a08ac2a71102113c08a8b1916220b4c58782a70b022bd40a982b90c2242b43ce866f161210b42879621095609a4585444f85a62c3c15384d107fb11347fc885d08a200da169cb11054e045458c885d006e0ff458b8c0f0f361cf422784d109ae50945868a6b26760b4a227c11516322c44607879d0cde0ff458b84ed0a16142421584ad1616469c58643fd90ba045458c8b1107fa303a169c2970b3a145458542a7822a0d1c58c89e110c22c4208ac115161e0a9c169936f162e006c585859909d610ac6908b0885a7045404882a793c20454587834122462c2c58884f908563ed488f8ece822b0454585912320ae0a9c1a04115962204542278b0d0856217426b936f162e4a9c3c7866f078e2784b7695b2822b113c58685b90cca0734b3c8b110afe05a458b842b0b32180c95394810f1a1e2c535873d0da6339cb3b85551626045429a923f055a068457482d31095113e1fb82db0a5e59cc58484292b6605c41e9c4351d91088e2aa822286df0d1c768436b81ea232a12bc5cf04ae13ec1b783d3089e0e3cb45427186d649a210ec73d0e26166c1f885df010e0a3c92841cf91e2463a091c58b0cb6422a04fc14d163a0a5404f8c3102462ac42ce85b703ca09c43cd86cf0e7a42746858515038a155460d94330a7a30b2091c09f186216dc2a181cf17ae144c61782190b5e027c618814d163a0a543cd873d024630ac2cb8817185a079428a86f51835048e3cc86d9039e2f5c4548b61029a2c7404f8c31172e048c3a98c2c839f027c618814d163a0a542898c2f0b6e073c24181910bb62ac42cb821d1856157c6168267172d05362898c2f013e30c42de85690ae2165c2ce8c2b156208540a68bd7043a157c61690d50f2e404c69885b316c105362de85690b3a2ac404f8c31172e53143ce866f029916f604f8483186115a604f8c3104e21e743378b970c2215a40a6935b156105362898c2f0656027c61881e50b7a13b427a84f1026628b40a68c1a8b7b144c617832b0b5e193426885bd2d22306a2dec21f0a3115a604f8c3104e21e7c3388513185e2f5c0e7953f2c4a2ac42d7821503ca10ac28c8c1a84e3027c1388c308a27027c61885b70a262d8497887851ffe150e86d8b968a272e5c04f8c31298a1e743578543145a144c95d8c268a27027c6188513079e2f5a2a1c09f1862144c2de409f813e001c30c8c2f07d60bec2948667184e150c5eb8569262a28b49c98b97022639422b4cb1d052a52fc43a856916c1150e333854310ca01c40c6461983ca1864516809f184e13bc3188981031213a426e8ef0858b54fc3e286f30bd60b1230cc5bd0376503458e409f83ca027c516940d163a4dbc61781bb0b7b05545eb409f8b7a306c21a842b09e6027a2dec48507ee4db4274961e8aeb113405cc451017114f691e8b968a27144c3cb827089071d8c7ff8271a98a2e5a0c8c5b7032108762db81cf03ca0874613860f09da14f41968fac843b07940e78981043a28b401b832d1f2605d4761421d8b6e13d410e8270839f15540e78c2d0c1a16f42ab90ad18561e7c338953f156248fc29e41cf839e30ac2418c2f109a2e5a241c1cf1856165c288855509062c742e6854f172e071430894c50f321e7c36c867122b254fc5b088891561120e1078295172e53143cd85750906172c60d41cf8aaa073c61785ab23e1073e0e78753156116ce196883e8a7b31d45b044658cce192a0ddc29510ee1bcc1a841b78cce4c520d2c8fd034a243c2f98911036e5ab430941b7836e24342f989110376240c2788068837717cc488826d120e13b403441b7834a243c30987851ffe17cc86a8910834b17cc0d2891100d221740db890309e243ac3cd873d0b8a0a5432941b78be624440d2885d0b8a06ec32b879b0e7a24040db96bc837701a42f9891109da241c13685f3122224340d2885d0c3223ec86a87990db2048c47e41a580d2186447d85f31222119447f82b1034a23dc106853d09e251bc48183d51fee241401a8901062e1ba43a78cdb121616ac0dd453d834a23dc23288ff0c3223ec2f9891129921bb43cf9696834b16bc10a81a500d217cc48884f10ced06962f989110b6e14f410a84650c3223ec0d286570f321b6447e834522ca5bea0d2c0690be624442db846511fe0a3c32f81a48a7b11942d985cd121a174c48185f3122201a430684f10ca21e5c80987990db21e6c39e871d0856186447d88ff056223f469896fb296a15ecb1f853d080d1196034867d11ee0cac0c486350ba6240c21584648c6b19f447b832b11fa186447d82af05fa17cc48894c50f321b6467781c50f361cf42db8069043e18d42d796028cfb17cc488861911f6536447e46778a32240a30cc0690be624442db861910ba0a5447e94c50f36197e39e8653ac4e) (q (ReplayFast.packedGroup 6 0x3b9c0c8879b0e26166c39e958110ba16dc2ef828f0bb215542d79677132a14cc1b48233065625bc91f894b0ab20a6c14c879f0ce21e5c80987c10f7e34c42bd82130e36022c3428679060a0d3a119c5af0c9a494426883ec81df08cc4cd86311dce10d44c980ef132213b43348fea81df18c411e84e91326136411984bb097259cc07783e7133605541e4423d886a264c26c823313363b9c7f384ed09ea2644a71844d034a05540a9896f09f6252c56f895c84673b9c11984351326136411e824b131e180c42b826b90965034b3a424b85b612e43db91d9102609c46ea82d90c4d08f631884e903a614ba119c9911dce10d44c984d9046613bc0e981a484674e3c0e9d40d119e21720d6d2f10f0a3ffc0c8d4c503a616dc0c88657298a25742788962832306b42db819102a1074e2db8155034a4884b6f896112ba06b62db826d03a5064630790aa8297052c14b826b06a1052e0d6823302961d8c7ff82ea829706b412581a5012206b411989ad032215542ce829703a20d5428a885d1caa2584367899102964d8c0e2823c846706b412588c5181e1e6c36786c30b3a0a5c30784ed051a10940d2823310ba554c7734233835a092c462842d0856167414b85b70416444c9638232849706b42db953f0de23ffc1254301869215ca135c5b70de61bc43358fff2dc647e20d6cc550b6e06442aa81ad298a074c92c895c835b06b40d292210f361cf414b859d0a2a06442aa896300da11ac3279710835b05540d6895907ba256a0d6c59d052e16dc86d879b0f2e1cf4809851522b625d20c8c59d052e11640c887631ffe53140d69221034a05544ac41ad835a167414b84590ec63ffca6287650cd61f7cb4b90d50bca183c8fc821109ea0bac0d2895d098a259a108c06d136906b62ce829708b208443b18fff10ba4f4c2b681c50d9216dc105826b24aa18b42f696d7080653140d681d284231d8c7ff885d27a6183c17541ada1a625720c6c16509de40920a8c151073225cc4d68301042225820a8c399135e25cc33380070c4a0bec0a885d112c24c3c0d6892082a3217414a815103190c8e22a802683a307441aa4303831234ba0a8c71502a2253a091c32d296e16bc091832282a3001c43283eb02a225ca180c7850b3218e409984d9134d08464d689af20960c648ad857704220c048bc92f108ba253c4ce8d6d09490c064d68599134e0c0431c84d902650c0617d8007134e189c2aa878d06021cf44d58cb102650c063c6873d0e9e26b42cc80070f921f348bc82fb05fa0c04181935f1352180431385550bb61764675852705360eac39b400b82b2002a225c3992406112c19c8273134d113e0ac802688970e64901864f26890e664d38973073226b44b08d1502650e662db89a706aa1cf40e8839910b90e364a782eb0f360e344d681d110ba1cf42db8399852a589c099438d85d64e8c3cb43558f360baea62896083a304cc39e85b7085a442449085af042a07442e68519132213c435f41d1924216bc39e936b0aaa10b42cd871d0e26098413981650b6e26acb3b89a91bba419438f899109e20f340e888f10e3509ce327838d06aa1e6c39e81330b3610b4ac0885d04e60baa1c6c1a509ea193c33490e885d726bc2db81a509ea0bac3cd873d071a24841cc84d1284a253c01e8960871b4424216813284e70e344d783550f361cf40d284f50b6e06240a282731242599c2688399904204ca139c5cd218e0a5c2aa8ea504e6153a1c6c9af12c20d543cb901312e60acc3dd9365129e22244904355834a13d42db8354857f1364216873f0a1509c607c81070719090633483988243112c15f847c822310ac30684f1266d0146028811119422e4c0908241180610b4a0690e1144e044c72690ef1ce109061208435281a32840288111024209045dd938e84833284028940d144e0444090842d203e1344285873f09d21aac89496728243328402881110482300ca068a2709e62fbc80f85d109d259cc07881212356235c2f442578242333c75d424189de13ac513805917dd04fe80f863f0b21043e4a38973021e25c2088d19100a202e63338c0a80a302e42278bfd281a04440288be9009a16e4a408aa9027e14bc120413f8b4a574c26f90bb0f1a301c389873d105617bcaa54051a32202e42278bfd022217443328b8d281a18c402881690b6a185409f81e52ba61e343ac844d171a05a430a8257097a146c274964a84af16d4250838128ae14fc2aa85570a6e301a09fc4452ce612ec3db924123920e0423f862709a2155460b9148822350342e886050c062d6412084b905760ae4b3981210f42333c12b80af276d02e62168483089e50342e880b909b21694243888b111a2e2c1ea813f22961f143c6878f0f222a9c39e866f0ce238a42878bff2cee05a44b984d908760d3c14d829905f60c0c08885552d6209c45c1413f87aa503422791910ba218043018bff17e638a42238aa7027e53f44b981891ff5121e2419191089e50342e88665017213642d2805102d218e426c86310f1a1e3c39e866f0a1e12ac94d8757196203b48e38555024902e6318804d090e13cc5f38b8725e6113429780b916a9121e26c85a5143e286c2dc852f143a574c30185650f1a52041b48db50e7a272cb268ddc890713642d28488889f169422784d90912113c26c919b0f2219c43c7866f0ba2) (ReplayFast.packedGroup 6 0x1294a35405d92c601b410881c106760cf442e85f3031245a414a895111520c9c4d881811366172402e81c30a9e186c32e41c3856e4b5c252935480bb145c19d94df01ea0c9c15b833d00ba0e1c91181af0c4e49040138221048a01f4a9441c18422480c4a8860712c504ae10789b70b8a0b1a045c1ad12a100fe0e0803f025606440e1804b01163b9c3cd87970f3a1c4c3ac866b0cde574c0e781d1108e08420e8c44d0b361684a4189bb06d207449848537070215542af8777137d074625596090421073e3ce866f0f2e19ac0e1804b0116574c4d691510421070e01f804b0116268c0c881c309e210320e1cfff057e1032095c04b1dce022c2dc859b1386269430190bb2ba6029c26f9481137a1e342aa892b0e2657ec6ee403f8382012c04583cd0b723b9c0e7803f095612ec09581d1134e231427b90bd2e0e070c3cd89b314f221720e8c4f109b209742f2913a825718ac1e685b90b3626dc23189af09d60b4c0e8913b0a0e23744e083810bce1d142aa91eb0afa1c7439e823c807f073c21a81c10096022c773803f136e04ac27984eb034a26bcb3995b32ddd04ae23181d1070204ac98489ae83a30f342dc859b080e59ec38c412b936e0e041c289c102561e3446191f3137904ae2dc859b0e7a17642aa8cf0807f073c22b808b079a16e477381d1090a13dc85e97070f361c7439e840708660e042aa803f118a26cc0e191eb10b900fe2cd84f70c1e0a3485e879b0e7a10cc0f883cd0b721c7420580c1080e0e0c01f871307de1e5c33584d904ba230c41584b1025507460e7808b03a2269c27882eb1ffe0afa0e8c1cf0c56022c1e685b91dce166c22281d109a209ac0e984fd0f6e0e044b182710e261c7439e882b07e2102421985df06d2155411585372bb226c2138c79b2989074e2dc81d284d716e427881d383a61c74150840683a71e343cd925e83a3111c7fc845104e1073e773808b0096070421a89c30cd233ec10841c1839e070416d804b011616e4773859b03a6189c0e887190e2e1c3c3b185d90b525604494884b0ba209ac4dd8557137e153403a83b70ffa440416c84a484d7189c6ee923f06d2520c26890731c3907460e781c103a6084416d86270096022c2dc8ee703a226fc3bf89ad0972151c16c825283a308441e685c90a9a0e0420384f303a20734ad981a483a7166c04585552a96073c0e0804b0b723b9c0e984b92ce61ac421a825302ba0b7475d41d38ec61c5c3b390a10aaa26b43c189bf03a317244d683cd086a08442758447080e4e3c1c0940d05e1073e0e081d104d6074c0e7876484d7134426c80910c15074e0e081d11dce022c21a844703a606940c4826b05c63b22135c15109f23b920e9d40d180221720e8c08b0382092c268852f281a21740e787651801073e2cd967a814f166c05395d28383012c274804b1dce07044d184350422211c0e7822d1f41073e1089675281a33fc42e930319bd07060458ee7086a07044cf84d903a659d20e0c4df0c0622e4135419b8296247a025c08b0096084c32686470cce10d43188211038216e4773819b029606443cd871d0e7a4dfc600936b070221742aa81cf03a2183cb8391eb124e5094b33895318ea05a20e7c0012611066e045804b042619343238667086a18c410881c11dce4e3c31882130096084421a864d0336073c0008cfe839f022c02582130c9a191c33384350c6208440e085b91dce166c4d781cf0e3a1cf49bf877f180217641c089c1059a21720e7c19b0426012c32386671dce022c3188211135e073c4d284350c9a0d541bf8e1d23c60bd46938d2b06090d563a2808b086a070477384ab0a190c164d7837f1c3a478c17a8fd3070a27049d884a501d239b415682dd092a12443858957237a18249af89bc85eb26bc76d848f2762391a0e7c3cd0b72134c5ad915110c626f20cdc21300964c5c045864d0c8e199c21a8631042207040cd89af01160f34773859b1a5a538c21c83971fae05541c2897d13820bd429c885c83370004226819a838313ac27884f3135e069421c81550002113467f86b70945012e182843509a2084c318808b079a16e4773859b0422073c255804b0382141c42e87450e7e1c4c38e873d1ffe0fc48c785a9032223c44958165043a06243218ee88097073c3188211060a10d4268821301163b9c27584f1135e139c00082370c92187402589571efe0bf44b541cf860a18c410884350116073c27584f109e626bc0d2844d094605c474e86430eb5073e3188211060a134404583cd0b723b9c2cd81c106aa052c0c888210f361c4c38e81cf07e10d56318821109a243b4268859b29060db41aa89bc86db13441e68631042216e471587450a150706318821109a207021aac36d09ce2692182c6310cce1a04108423da0422172109c2130c8a18fc7738836842716bc318808b1dce10d410882130c62084407785831dc6134c77284f11fee2692109c4350b06022c0c4931725063fe42678155088e47f40a884eb07c503be333852908ca08b46a2408b81de2664045899b0cce084c130829510ea0a8c38a88651326252c1ed896e842703bc4cc808b1336199c8c8884a811703bc4cc8ee70b3616dc0a58191123a1e6c3cc85af0e7a1b64ac085d910ba155404589970b9a1c242a7895d07960714b7d894b284a0cb4268821c811703bc4cc814b123a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c081406f877e0784090814700d501260028163040a012401980051f52058c72f80651c36038425b8ec502c6567c06681791f29012601980051f52058c72f80651c3604b4015803b0e723da40028fa902c6397c0328e1b025a04847cc95a509661ccc39a86990d260e2417f9328806700147d481631cbe019470d80e1025a01241d883ad076a0e9c0638fa71f323ec47ce8ec50b7e3da401981190d421b849709175060d00ce0b18e5f05e602bc79140058df23b14a288faf006601dc7d381631cbe019470d80e1025a3714acf80c3000a10040348f9d0a023b147d5814920c256346bc922701b201bca25810b0d1e1a3423a86950d063e64082942b07560f941618373093100ce7628d8d00ee058c72f80651c3600cc1e083bb1f3a022c3bc84931f5d022e7cc8fa702c6397c34f86fd288a3eba019c45700ee3e9c0b18e5f00ca386c070812d005600ec7628b15090a045c350869f0dc202e47b4808b00663c8c04d8875019207bc87d83a51f3a4f0408540b982c6397c0328e1b025a00ac01d80950c3e21d47d880c90766351a045c2c302c6397c0328e1b025a00ac01d8f6922ea02e443a80c903de43eca3283b31f32022c7d84077a92a3b12032cec5033203e47d58ec500ee05040b18faf0a020604032820514a2061c066959e80cb3b140c095df1af23ebc07c8fab2982058c72f84791f320eac03294511b89060607c8fab1f5e140403b809081f3039c762807726563ea407c80910263140c7d740f99d8a039c9958163040a3b14a60847b1f320a2c6bc83e5026601de76281891d8a03e403b94c12bbe35e422b81631cbe3ea40988f99090a05cc7d78dc5033202fc2818401033901de76280771b8a03340b9958c80ef08dc23b8fab01f23e640e08fa707563b14b328faf088a058c72f80651af201dc0c041c191d63b120ccc8eb1f4d03e696a81631d8a03e4a604181a9c613ea0b1c15d1d8904de20a8f9c824f3a5cad241219ed207ac7878f6903ce07bc0f98f231e8209dc7d8410b87762c5424e8e5f090a05247d78293114a35e406d80cd1f4e3714acf840128961a3c34e8779046e386a063c3a7075a3e741ae8f98817307f411c40af86ba517429692c30a9206642078496813707dc11c408ba91e00949704081999e4472036c445248203a42f8404580ba1134045804509a240742978d8a808b022c040901f00da4e2c022406d80ba022c04091231e0a01b2045c05d02dd020602e806d0a5e0794226800f0312020428b810b01160c74b6088cf16f5022e2268e9f1d6d020602e806d04c2113404084a3095212f41a081f4810301742978035089a03b4274839480db0174036808b0102464487880b8811701b404590f100a22f6a045c06d089a045428b86bd15e101b6036859900ba0c3cae0858109a20ab48ef863880db0174036808182de2d02036c30f10ce174402e800f061e11345e282b3245a19b48258b7b0de211441a895c1052e134456d93fb1c5203dc6a084e880bb503402e806d02aa0452036d40d15fe01b45a0859907fa13443ca406d8cce59e432e857f0c9208b4ad9405d80ba01b40aa8b8c80db003c01b805d00da005c1fb940d02aa02040458aa90e2a0a542dd8c0b0826301c300804d1ab1022e2e48295001e1b3437b878d069a0bec20c8c0b0bee4d4c2b784d10495020614a816904ce06040e48555180e199c173406d852a50348fd88ef10ea05a45c682a304ce06042aa923f180d017602e808120961bc414a834d05f6106202ec05d00da0206224858080db0a5410786e90d9e031c0e28bc51ac232242e4951b02c50176107800f006e11342c08451055a3fe418b84d10405003e036812b0116020442e805d12ea0c543768791001e08442cc809a810304ac007940d00ba08442cc80810f0a026e31c84d12b810206007812120961772007c05d12ea08442cc89630566020400789b0810302bc42e812b042201744ba8963013601b419981210b32104c4d985b5010251d43b24081a4321744714835f247e15542d685db051e5484040844709f502be095821100ba25d44b1809b00da0ccc003812108d2535c4d984131361026e0578923118a269c0488189052e026c4c984f91e7a3e447f982a304f2049ca99409b80ba25d446280af12460a5c0488189134e04ac09082110b9e026c42e8963026e044ca998e9904f23962057c09103860174a3781c1088e0244090812b026e173c462805d0cca13ec0c48341015e54ca0e0c1210256070c02e809128de26142e7806d042215bc12f946b09d21b047cb89b08257258c095885d136e16dc090805d12ea08442cc94c52bde1e6c491873d042a07044d885ad247e15542ec85191dcd07064db94c50f2e19ac8bd8210825701740958974824301744a8897504224bc43c2904b2371022e00d81c280bb04840e0805d124608442cc808b136e001c3b082970f1a1e4439e8671069a0bec31385551fc20ea2090c121203e070a090c06d09d2070402e89230422111425c81210a2e0af44a881cf28460da446489b106ea113a0e7c2110382111428b895109720ab44b1859901ee18ea0e0c1c1038700fc4c241c189a20174036901f0122022c4db912306760624151959508b63a62045c05d0296248a02ec05d136e0844045805d136e16dc4b1861121561e5c3358211115226c490282b70422) (ReplayFast.packedGroup 6 0x2b94b4140738496205c61f40098556342c2ae85b722120a5cb138c550862095440b85b721b62b1400486f72a7d002610585b70c5a1b3caec874d2d2a01cc050868f0d1a1ae400483d084ab082c288859d0b6e18b412a95810eca1d8c3ae8fff0d925a5c201969484ab082c288859d0b6e18b412a879b2d2e0fe4200875d0d96444a12ac20b0d9e42641fd9694849733e40764245a6ca454ca9f42438aae42c49a7827a847b00fc04f4239865e00aa0a5c14b124108ce01f822084570a8c2eb4221931a052c48d40ef852e03ba10ecd4f2a51085e75d8213a21a3a62108c0bb1b520c746d3420f95de0ae444e42059afe35ec2818d7c8407388470f85031c4507f698481f5871e07d20fbc1f703f3190c06a41f7800213a402087b703ea0dd41db41f5889a02be0a984fa807310b421a803900023e2c97e8eba807313442db842d2522193c21a84f10b361bec2928039061e02bc6ba8af907262eac30690d5027a22f43cd8797051e2eb438986a50b5e0cb4119816107be0872057c037031201e4057833083e73e440ba8ec080a7014c50441f18b7244220f5c0510229079e6f981a505460d84a9441e18b1615fc590825a83bb0b5423e41d383aa009a0e8c4c90a2d073e30e8386839717ec38f83910835072680f863f044d05de08482ec818b07c401480c502ee210a076cbc103862f3434080ed0cce2f2a076c1c3179a18c42cc81c91752006c02181cb21e22e3c5ce84d9085a466c68f87850f1e13bc825866f1772143c226901f0956128c250815d01da095c1db91b900822d3a0e5cb01052a10ec4b241c9839228442798377173907260e18bcd281a055458081bb171d070e4b28bc103863ffc6078bb92d2e43542788bc904da2ea20e1c1c309b62e720e1c7850e7e1bc49a98bcb2a7e0d4caad85af160208545ce85192c422ea20e0d53300d106c606d88eb26360ba20d7c3330055067610f950a828f24a426c891a8093051c0244199806e04620c3c50508c207920c2c57f050d012601b8048830301840fc417b828e231a0abc1dd02ae19a4015412f9ca204bc442415794ce09549c18f5f03ba199419084a50342055c0ac815509d2538c2678027035e4fe40bd81891be505ee226817b133a26b44d496cf026505ee0078155034a13bc22684e929c60df40d2872102f6044c7398d4b1bce1c04734417b92ca25a44af96cf12b505e67668ecf0a023b220b1cecb2de23b3a0a4c32529c6009a09fd4a9012900ee01d8d9a826f155c3ef412789720b744094121a516064208cc06507aa04844ab8137023225540c8814b0f2e245480996672bfe251c093885c823304dc03283d50c62003c08c90f9129904de09b84d1001e25240a4813f03490526090895502aa04c209fc1211042255a08cc95500ca04844ab87e30232253a09bc06507aa04844ab8949001e06440a5859b085a1e6c1488914826318c4334812b866200aa090c06502622534223812b0cce003c090894f0036448c0d281890b8e13bc76041318256003c090894f0cce255467484d5254e252c3c7801b0cde414c0d2412ba0ae0192090c0651292048409590570b9e11bc09f412b8242251c80f810d09a20f544aa84e923361e1482587690256245442e8e3b1a8104ae4a38127a2d62512090c44d05c6448a08cc4570ead045e01f898a82170a8c45641058aa653442a74103812e00dc0c480970c9606c418e8ed081df0834a9b4097812e191ca1280ef0216040c04b864b06520412085c0970c960ca40858091020b570c1a2410382ea4c142c18ccf295e101405940ef801e040c98580ee8207192c323857f012e0ca41a28175001e509416191d10206084c95281052c660a5c43a910d2cd6351420e8672820b052c48b85251231040e4ad891b131a58144b640f985460d8443a40978c96509404b8ff3221a59ac0758c450c9603e419481051736310c2928bda812f045ca128875012e56547e084db0e49025e08b86470b0a160c2bf864b0652509404b82890206048408c8188824302cc1d180e702b604667fc80908207040c61e81e32609045e07c81050255042e06a864a820b3b44081c6470b063fe432393170e86160c2678447162a1d4207cc6470afe198a068c45306cd032631783588087016402140c7825e0b2a061c81d1be5014e02c805280bb017404840c182f646aa05cc2170e0502be3f88e9c8137145cae1408b9d5639041798e8a80ef1894245862280df28542718a0a80cb00fc4a44057888a4b3a024c8df030900ae762802b006637140608f41017e35e40618fa7017a00140b18e5f00ca386c102959f295e090c655812722ea1f5a019c173031100ae0028fa9009200ac0988fa6805700ac0028fa902c6397c0328e1b01c204b4102959f00ae3b1435180db024e1cec01984b4805701240028fa91f5e140c7d3802b07420e9c09b92ca805700147d480491f5e140c7d380d11d8a058c1028e5f00ca386c096802b007601dc22b95a5077e311c03792cb28ae0d5c33a83f70dca3e7203bc0051f5201247d785031f4e01dc8cc8ec502c60814a3983f7082a105c7ce84a701160e2c0e5853b05923e62045c00502c608147d48e5f00ca386c0968ca280ef00147d480491f5e140c7d380d11d8a058c1028e5f00ca386c070812d005600ec0b280570d361a7c349803321f601bc7cc95a52652)) (q (ReplayFast.packedGroup 6 0x133a009c0ab0312004c0118003011a16041298269016213cc27a816f13362dbc62784d72d8203fc37f8df506362fc2058c08d002616040c48ecf01e63322046c0ab0312008c001808d1d8206240018023016e483c33380b0811b4dbc04640b7acf2023476740b1a3fe02ac0c48023000610d474e922b11363522055c0b10006008c00980ab016e199c4018435001e06248c891ff01764fe40f2952d1bd203fc7a740b7831202349078ece815702c40018189004602ac33391a30c9102c60c480b11d6e160402285b081631604226801301e6164c8da40138026008c0c4842300060adca7881230b020a8c05d90e1086a54a47578de88027004c15b85810006004c1948189004602ae0468ec08027008c1a2946f0312000c767808d0b020aec00982691196214c03e8d571b5210d4a2b8ec91d8e006420083e509ea307a052cd01085a10ac557408d95ae39aa01ec4c708a1008e2ea803d0312000c21a8022807b01a404680a50652069400180ab09b628ac4f984f1007a281a055c189063a21e2046c0a506560ca404640a580d2000c052832d0156286c05689ca815702941968069000602ac52289db015b16e421582ab221102ae05281a5031203e4196806909b605b44e640a5800602940558a4513ea1eec50440ab831201a4001842b068a0f4a052c06913e228a450d84f1007a2812011c3631d75000e1ea800326da008c05286450156190c8fb40ab8dbe0d12052c003004606249b684c908fa16c475b4067829626ba011d36d0006139c05b83d50332055403380b103fa024405680630156029487994ef083e0d0c2e58163073605c40119323040607cc6df8e591f1a00c47c540a5815a02ac02f8063016e000c0cc80b103fa019c0aa936d09ce1d0c9908dd106861c7c06892cf014903463248185275e41c2052c00326da0554056805f015602dc0cc80b103fa019c3a18dd106861c7c13080632642035c05e806102ca0fdc31f81cb20de511c09a80d11d563a640f78da7014a1a3c36e808b060d034630d8e991aaa3b0c75e8e41019f03146d340ad800602dc0cc80b103fa019c0aa936d09ce0f540678743087e333c74b83b90e3e03441a18ed11ba218fc20880ad061a106c010819502ed033e05b8199016207f4048806702aa4db41ea90f30686058c0b8818f260605040b1931b278205940518173019d02c6033815526da0f5405891870e0a43cc47a40b1816e000c0cc80670162073c0a984e7057618fc0aa936d015606ac10782270e8623d2058c067016e000c0cc84e707aa19242bf970101621c1494b81f5035502c61ea80670c9205549b690f31fb20d0c05591871d6d019e0018643016e066403380998c4a025e26481dc80cf000c05b819903ee190c0aa816526da139c44d9187046e3d6426483af03ba1e9403395530e3e02c406e90851109019e8c38f0a800702dc1ea936d0006019ca378ff7099e00d422a8027119601f404b95ff0ba6096488683450745025e0c483471d9e025ca1282a31d362354aca84f52a09025e08c93f922fd019e80e8455016e0664a1294e3203e024421c91a700064db41ea8067027605d498b93c126464a0c58a9671012e4cbcb7f4097812e228c0818f4909fe3d1a04bc15106c23d1c729848d1e95019e9b680b70332025c80e85fd284a407c0488439234e000c03386410bf602641518361059e226c1a1870502f1019e03380968133407c04880b70332509421c901d234e4db432685fb0546026416795050d6613b477884d70e4502662c3889b013229dc6a88103aa0a13b4359400382aa599c1ea8ff703124db480f80b7020604f40018118827b0ca415b8067839e019a001c0b7203e4db40c48103027a000c5be8a8906e22dd209ec3d50b1a19044d093f91be5000e15183791d46135c5b98a8513ee000c576410383124db405b80970c8e040c08c40f9868a21e205bc2c307aa4db405b91a7006e003c07c95ff02aa08e409e81c9052e01c41258150827b554c38f83b907aa57fc1979491042503e69b682c3016e00dc42e829502aa03e44be869712d503e62dd8295001e06443cd87970e7a404cb13877b12d902de9b683d5031203e40a2820b2bfe0d1c9668ecd203e085c2db80b711c21eec57b84db0ace37dc59c40b79d6e045414a8e9b027a18a405b4217842e238460684db17c5085eb2d8b428417051407c818926da0b0c197820b042e0d1c75b420ba03e082c32642178ba60b0c0a2832f042e16420a2c0f903124db416183d5028a16340818645042f18fc0154103a03e040c320820b80ce4e3449f8df2828b051407c936d07aa3fdc0c482c30692082c07f93f9069237d2105c2a30e463a6a0a2d36d07aa085a07cd36d07aa3fdc07c81450416085eaff832b06925bca105c18904160f547fb858d0ba616ac31f864104422ed4360901f00ce0fa40d59701087d05169b6800f034a062416183d5028a57fc1978ec1044213d4216892b052e085a0a2c1a510ba0d1c470814512f9092e4958dd3123d082e1b082a3060103e69b6800f03120b0c1ea820b01f208e4110858d085a16ac77494af2b32147c3228ec4841757fc932836e82d713bc81141378dd6044c277816a80e7183409b40098496002412b80730496095c10582550b3a216c2e58c1e84af092c28882970b6e18b4050820b8dee40da050c20b0d86) (q (ReplayFast.packedGroup 6 0xc5e241b7800632320d9c00314c906be00189c2833f000c582419d80062eb20ccc00317a506560018c0a8327000c63e41878006289a0c0c00314c105ee0018b4082f3000c595417780062d2a0b7c003190105b60018c1882c7000c6334157800631220a5c0031401052600184e8828b000c611413d800628d2095c003173d049e0018be08247000c4ec410380062972024c0031765010e08580a5063a000c08588df0086472c87886688087029408588df20be34742c9844d272606f403d861d1c3a0124021826f2a5a040c055410b80060cc40524103a24610f40c38ec881f3000c19840498006029419891c9014a187403d81bd063a164c0d28e1d009203e4055406f800601ba07cc003089a06948789123039a1cc405d839f1bf20ffc51d40dd86d637ca065c4530195029605580a510be346c068c61d00f20114007805d2726159c058c0f5044a056a055c0030cd1029605580f502b205240aa91c9014a05ec68e88df0c3a03d40ac861b064211f42c08453004e064c96f80b102aa472c1a496e7087a33fc0e040b180060cec33440a591be02ac07a80b101a20c846a180a508f903460ac8148816302ac839815511be417c8e480f502b2186c058821f259237cc0d280d1064a46ec0ce8181004e400c45991eb072246b2068c32108fa029405bc27f2a6502c60aa905f2392472c964815703cd02ae46f815520be13241718eb6814b17f422a845302b2067c013408d97e213ac6024089a9c6111c2c78c9503663e0a041c003066d010eab68ecc80372a640018a9f122e1374021801b089a020c9a990f10f0a2a3c8258313055a11f2021c003153e02340018aa10112010c5478a9f01561e147ff904b2541010e0018089151e010c54b844d15422a7c2788a93203a09b426887c715390226550808909ea05544e440898006010c54b844d153e02243cb866b122e12fc06840898006010c54b8aa1153e441454e826d15260ddc5484043890a029448b401b80062a5c54f8089008613bc00d80030312020c5458ec0814b000c54f84dd15422a5c0588a95088e02944e49017151e02dc30280d18a2e29fa05bcaa1152e000c54f84dd09da183c54885a52489029600180a5153d02c600187e3153d02960528a971542233404840ab8ec2466c548408981120296052940d14d102960018a9f02aa06ec547408d89ba245a044c003152610ac54f89c901121e3c33783c7122d02260018a9f005e245a041ca691532000c54f82950876245a038c03f12fd019e0018215098a16dc00d8067179e0acc30890db0f361e6439e86d90bb2177c2aa828f2e2219fcb064067800608542db801b0c1a43543cd87990e7a1b6413d85d90bbe1554147923f2c1a070c0e282b32c265c42032c003035d012e001812a80730adc2524023800619a4085401983d62f6a009c2b90bf1000e00180130032008c025803700ca1134046807109ce019ca5b84510786054c13e8083007210ac026842d014900e626885b70156022401c80a58a4a2e52044cbd517ca05a41218bea80e301942268013009600dc2288ff880cf000c011804b0026019401b808d00e213440fc806680e310ac052804d085a55045ca40678026000c21a802b0112213a032c08d00ce012c00c85b7004601c40018133157e136c03280ab89e24a42033c013009600dc00c85b7004601c4001942509a22afc0aa929109e22f9c2928ba4809701c401180190c9e012c1c6844b00cd019642a8be68097008c00c8013000610d4773804b007e06442788797202605544b680ab23720192055c581057210e42688fb51e5e359a038c0ab009601c400c802309da183c3af879d0cde000c046804d2c362f52055c0710032008c276860f0ebe1e743378013000602ac058815512d902c60018019004613b4307875f0f3a19bc055842b0f361cf40f88071002600dc286850b095a134404f94251dc20ca455140ab815600fa038c019004613b4327800301a201c411980b1016e2aac3d984d1284a0192058c00300e2006432782332cb202c2038c0d10032008c276860f0ebe1e743378013000600dc40887d3015602dcb2c807081a3006401184ed0026000c06880b709ce012c01b87d3284a0f84038404b8006012c4bf40d19ba620444bf40b78b6e027c11e84db085a4a42058c0190b6e183c0098003006e31d403240ab89b65882011c08d01562f6c0018be9079a00642e1800f171a008c02681e5298a13843cd8e2b0e26168460340ab803202ac0588525153102c601180190b6e004c0078037012211342288581055a054ca5b83c304fa020c18986ed0f3e435486d8bc2815700642db95ef07ba2e6a011c0130122003c01b84e7024e3b8200cc01300460174011808d181a008c0018c610026003c048803718862f1c2c082b9245a0a9c21c86e903ca13443898019105641042d08369196e2b72011c02326de000c01f898c8047008c2948013006e1c540558013000606dc33382a31d5e21d2055c0030cce2892011c003004610d400c8ebb0026008c0018019086a02260ba8f8a80470224011800300320cd421a884f1dd102260018023002600dc196931301564c5c58a928302ea02c40448acf158e2b5421384eb23a902c6612809f026613ac2568fba8113022410240ab889a00040ae84a2811b05540094023802600dc273844708a2) (ReplayFast.packedGroup 6 0x2862dd80a080ff136c26b809e80e313b4506406d8aaa0312033c23d131900fe2798ec0803300fc055803d0032019c0e690e3039621746b081f080cf00fc32d806702a2113401e8019022e407402c851d029201b40798d410bd216b40844067807a003c242800700ce06940c484ef1dda12b40f384a502524e5c0f8406780b2045a01fc00f0d02012c01e800f035e00fc30784ed0ebe1e6c39e81c926d6374c2aa81e70c46111c0ee8fae807f003c01e81af00ca00640a881910f361cf478b81c9022e01fc216806704c900f60078019007a06ec42e403d8b32006401e8119056218148f0403d80e24d4c3c2904b0bba00fca0681a500e24d4c3c8867106a20a3c3c7866f031203442e8821502a2001c0c684ef1de2142c01e8041084a3b9c712823f04760edc3ed4071807e50340d284d109b21354ae0814d02a2001c223818d1126387201fc59901a2006409881bb10ba085401f8121032213643cb866b22f6261c2d68413247e14644c48555022201c201fc131015600ac2cc8019131a08f401f919b07aa38ec3c58785137a1ca48258601017e270413681510316269422383af12d6155418c857701890346093800f021e087c068836105463cd2093c0ab00c9043e03280ab00ca087c00c8127067e06940c4818d1d820544279810e824f21741b082a31e7a367c3bd831102320ab40e78e991e7606c42818f38821f0424162801b123a0acc80f84d11cc904260f8954103e5034610f940d2de5033e0c48ebe8033003c067897d01a207bc00c842d09b2215c0f540d183de18143018119095e25c2067c5b703de1664067845712da03440a884bb0076043c2aa8605018903460f784d91199033e4b880cf02a207bc301825701f9033e65a80cf0f0a3ffc0a4901f0f4e25ba067c97103de574c04b40c58fd2452a061c083005503061938118817f155c65890b5118502d62aa803a812f2e14017c01917c6049c0178bdd0c0257d2017c01917c6049c017842f16a500be093809708262a8c2d3802f056a04cc00c8be317b613b432c87970cd64d0c4b64097805e00645f18611024e05a404b923f0aaa166429896e50fbe04540e2828f0ba60854b0392a50509025e00c8be302d22a8c86a87970cd6049c5ed87cf12d900be5ea801917c6049c4b68bdb09e2196426e880c80332f6c00c8133012e28640938979005e027a00cc09700323fe40178148812f25b404b8037005e09e204bc133024e01640178bd5013e33a45ed402f817e2f6c04b802f0f1a1cf4093859905b6129401d80b505720aec4b68555253658fc0608bd5002e0204172402f824e00bc4b64097824e025c5a940bf8d022f6a05ac2db007615540998bdb12da2e1426e93530f1a1cf46738bd500b228648708189272d025e97887910ce240d45c2403b8c4e000c310401987aa00ec04b8be903ca00640ca8bdb0c06137c45c4097812e00ec1ea804d016a13cc50e824b030e286430188b903d502d61018bd517ca07ac26c8d10812f38f41ea804d271d00ee01d82610b120d04332403b83d6049c2238b8508a24bcc5a9402d855e557a006d40f035611dc23884cf08a25992005c1671b51000e02180c30156186c30e80b5000600f407a802d00760b5c00580cf247e052424080d1115e00346ff403b8bfa1472016c0430c36187405a80c30156025c001c30b018a4b3c08481dd05c20c9c22685ff08aa1134001803500ba016421a8cfe8007538c21c80eb119601f4001800f19ae159a001c02d026a075c2f9800303d23bac7258d5f10da00ec6ae83b5091a37f474180bf01c207b48d741d79c1e335c137952d02a211849cb895e82134b3ca718013087203ac0ac81d6819f010c18584730211030e055861d0086030c22394fd094a0b64240851703ba02d4185861b01a224dc21a910d00b2448c74c911d01620d047618ebd1c8209840678d54818705240614173ab66024209fc21f00f1030e05a804306120c2c30e80ab027e44749678173027e078487880c30546003c1b082ce83c3087c0ebcd6301ba003a0b9c0ab2cc203d4a5788cb19fe0f5c87880692b2a087474d413f86120c2c0aa8439264a1604048821f1ac503ae19184fa804300740108274818b129416c8e1c816b062405a858b099a02aa05ac16500860c24185861d0c360314a718439003a008499284a50b0217fc0ba815502e653040759283043e25dc09f80b481d7010c18581752bbe02ac07581e10cc9031630d8043012e0c2413e81650c3a132423e82b9263605cc0b881751166034c0eb80b5816a39646df8d711f1a3e4c0628f3484fb0364055940d0551042e31592388087042c0aa80428007000c39841478006051a08bc003022d09e600185748483000c12040418006010203fc00300fd09de001888e84e3000c393426b80061cba049c003012509a60018d8a84bf000c71c425d8006575212dc0031c15095e00188a684ab000c3f3425180060942129c0030f95092e00187d0847b000c231423980063ac2119c0032a5d089e00191a0844b000c3fd422180061fda10fc0030665085e0018bce8427000c5c9420f80062ef2105c00314a508160018b3a8407000c5f741fd8006290a0fcc00313d507de0018a1483eb000c60141f3800624a20f8c00312d107be001897a83cf000c4d141cb800626fa0e4c0031315070e0018a4c837b)))) (q (q (ReplayFast.packedGroup 6 0x20c15b84a5016a07dc30890ad0f361d3c0678103038601b40c080090aaa010a036c55700850026004813701050026067808300da02d41a481f924060024091413781ea0adc23e85cd23d6153c1b281d5089d033e0fb80cf024633e405a41358a3200e2067c0831152052c0fb82fd05ee02d2041c06d0105008e05c8881004602ee055802a804702e41938241064e02e4011885d064e4d5c3c287911ffe19c4a62953f003502e605d80b906762174190831d067a147425280cf04be51a40bd407f80fe09a205dc0b902aa448c0c484350cca17446838ec88173055405d8261260649b4a4f80b9063a0c8488e851d108a07043958cfe817302ec13082a3026a091c12481cd1be20c7c05c8159054a12940a494e2826b02ec13093031d6d02ee14a813502ca062409b813502ca0984a9480bb22460c7474c4137826a05940c48e9b260e04ec0228137059d04ee0b290e0826f0c8428e4135826a05542dd8069034a13740c48137045a3a6209bd353109232f209ac64f02aa02d2039c59700e504c6130822a807f00fc091412991260b7a090c0ab23ed045e09b922c822359cc25d911d022214bc920852b199e17441ea8d411c5204fa008c44d0976189428b88df002104461a091230a5d043e06a8036821b0eac1d98cea820b055400c40ff886a01e207ec42b040e1aa43c140f18cd64d0c30940cb89d62eba002c61d000a000498d943b094a06aa05ac1b300db01a4036842d027902761a0912280db01b40fc813d0b361bea036c5d1249207dc0c3806d013a0524ae0409d83860acc317813d0ba2082c0038617088601a4256872d020600ec2aa855f0302376465880390eca0f548098e29013901b60fb80b50196082c30b8007027a00e4214818705661744034843509d601b40c086bf0db600ec2aa83f50ec61c5c31983810aa6071417c848f1fc5032e29780b583ee04f42cd80b500d209b43db9673097610b40c0838101e2178c2da8615044502d600381f7030e0acc2e883d5267651bc01d81a5016a38a4268937127f603dc3fe40b5830e048caa081f6813b456c091406d816a376201cc1fd00d200e40368a3b013a291407e84d914550276065809d088e145c07f89f480db00e404e806903fa01b48788a2b06c6279426c885680db29142db80cb03fa166401c8069097600ec0368a2a81ff02740fe8a0922d243c44f240cb81fe032c52240ff83fa01a451c92a70f0a3ffc11740cb819607f40348a39254e135451d84ad0f1e19bc1b1850e819702740fe844d0a2e43c44fa89e522d2282201cc09d03fa180c51c8605007227d204ec1fd00d2027451c92a70f0a412c50d922d1411029693b81a4813b286c0fe809d0376279204ec09d148a07f450d8a09014a290406588db13e9032e0fe8069019628fc05f8a2a81971744aa089cf088e03162288e28814b286c04e8a450a5e282415985d100d207f405289f5018a180451f8413007e28ac26c81a6818b282451d81fd00d215ac2fa8a2b0b32031416d80b4814b28ec5048617143607f416188270dae456406581c5020902760fe8a1b00d228ac68a8a08810702ac78b405180d20144226825526a61e44338878f0d4e1e147ff81a502be145c04190d5206a585c4ff826d13e9020e50580ff13dd014603480510f2e19ac9538a1d04aa1e4c505405180d24354b0b80510c0613540418a1b219a2822041c26d0506284a028ca4b04da28e2021d0b1027900f6021803d069d010e01f80430de61bc43358fff2032488486a94ff09ea014201ec2fb005e0194255803c80cb02ac312403d807e010c032803d097613d404181330c1e2fe426e814680cb010c032803f03ca13d404e80012049027603281e5008600fc564860f17f2137448f4043805e019456784470156010a041c5a509b21512021c0430055019622e803f005e1e3c3378065013a13548298ad5089a00bc495818900861e040418a8d021a5b02041c18901050276032802f15b901963c28fff007e488486a94ff00ca01460288ad080cb1e147ff8ac480a32b0c1368ad8807b00f456e805100ca2a22028c03d00a2062422280430107145c1184065885e006a021c043043d014601e8add007e2b44a7f87970cd6117a021c517010500fe01e8069003600fc4e382fd0312020c75580a5005500fe4ed801b034a13743c989cb056e16044e984ed0caa1e5c3358aad139900f601e802f8036019401f821f0312006475b9075068216442ca93430f0a412c9168051005d00fe0c4803f0586020c015801b05fa010c755403f807e17cc4e3851721e2111c4e885f70f2219c446a8350807f01940c4810f013a020c01f8a82813b019428b90f1088e0274277920b123e011c538409da1e20adc2c0818915820274539410f80ca0624891831d06423b04277810f03a20f3c3c08920821f16045434065821e019410f83412de50196087804500d206246eb811122460c74032411180d229d40c48ac3013b0274108410f80d2062400d804521e22b44089821f1d6e01964898e40807b01740aa8109007a05540328155043e006c02c940d00060a8c08781751d823a6435984eb14dd043e0e68eb70276077a01ec01b02aa503401e858101ea054c032821f0572000c08781cd1d6e05740ef410fa81a196c0ba817d11324294045403d82aa00dc01e4109806e0062079c1891de9) (ReplayFast.packedGroup 6 0x10ca378040805f02e42e78009005e079499d82db008651bc02280418312438401d859101621084020402f805e0114033402f80c602e404e8b9b2ba61e343a7860307aa155485880ed0abe38ec5e19719005d018e05c821300c6067c119955080c7415c05c83d50256018c71d8071037a04ac21680b904da04440254071801206f405c83d520ae04ac0318e3b0006173c02f820f09de01c499d804328de063402093710c4d01c6076812b00921b0412d8b9080c7084c0de801b2a7e0a5c12286f7055a1cf467085810aaa017c01d400b80163b3a02fc0070155002e0058e42804f01c402f944701b6033406c80bd00c2018c26584c9029206240b28091029e054c10f8093004e32e403a81cd05ca0e741b38475105e01cc28182c080eb02ac6e640739cc23c946e38f4504c63db2038c18900df024c21c403981a60364037940d0c36017405c804300b2059406d80cd01b207ec01c81711e8620e2037c0b90086111c094406d9ff21134228804280d302e400c405382ba0a7a028c3431c7a590a023c04720dd012e07682170256090c02440478722074a021c109031203e4084800903b203e400c80471be6010c28e40478212039cb46810701f254cc0044043821246da01fc2db0c4900b687c813307aa13e460f4023801200b401f80430156011c0988022808f04c408a404380120ce40168126807f00b41878126805b002419f802d044e0cfc15180b9043e05d474c403981720b6c10f8f3b1e7a3a642819317286e3ce2016c0090172016401682db086a05cc0ba813e805b166419f82a30172016410f805d02ea3a64537872306c210ac67484e3049a1acc3c795b30cde5bb2004c039017202ac004803f007202e40218a0325e21e2c3698a17005a0294527402d801200e405c8043007e280c50b92f10f161b4c302802d255606843c6873d0e9e1ffc2cc8457008e069407d804b14be068c029852314c6042c2ab827b269201441ad85db021a0a6c3774053808600e405c803f14060024978878b0f1a1cf450b916913da181436992ab034200b407b80470096297c28882fd0f0a18ac03a91830aaa33ac1b4942314aa4e7c22084810312187c75a4051801202fc034404ba25a3bdc2aa8a63146e32c40344047807e030a021c0690012166401f80430c0a27bca6280f10f2d010e0048039017202ac03485b70b325b3424d87851ffe5314506801100a100e601f80390156012a01cc039009e01a4004803f007227c4978878d0e7a16ec14a9627012d00fe01c8053008e28a4004803f144645ec3c6873d012e07ac2dd82952c4e01a201fc03900a628140218555247e00fc034803900a6011c51480090496025c0f5842d0e91010e01c8053008e28a402180090c5601b40b4855f082600fc14b824b012e4d4c69d81eb01421e32036c03900a6011c5148267009d011e327804680a702e4023c043034a09dc05580f28087010c1e780470156134401c800926a61e44338955b009d011e0218f170b0217f404d4043807207440d28043009e01a40238008809f07ac04b40438072074450f806909a200244668a288073002401c8043056601c4b1a4043808627bc158803910a20022021c0090072014c036806f0c6e1e148258043141a486c2c0404380d2002401c8043007e014c036806f0c6e1e2c3948a0b08ce0da490c804f01d901be03781a480db069401c805305660024a61963480cf001c01d40538072010c01f800900ce16b490c81b9034a0da402996510eca01cc0368aac80e7111c91f85550012104c51985991fc211442da806913c638ec75385d880a70024021803f00ce281c2d2923f0072014c50b90d70abe284a029c1a50012281c556878f0d4e19bc3c687130b4a014a033c06701da01cc004917b0f1e1a9c337878d0e26167c0d28053888e002403484dd02be03dc50380532c82109c1b488ed0a1d01ce00494e9142d019e0d2800900720acc03484dd2c6900e60048043007e00e403385eb0bca52d49bd87850c7201c613b81a48073002430186050c02010c01f8039141629244fb8413149635844f385d12a4100e600486050c02010c01f830f00e227f42d6806913e6166416d81bb0222136401d89dd13f218e42af82150a321e344ff91d3007101c60048601008600fc03880ed00d215e40d24071888e00240d2807104ee4d4a038c5eb0f0a412c188922d00e101b63c2904b063215c4272806c80e3277c2e880c480db1e44338878520961e343898319041215ec1f980870351019e00486050c02285c52f8a030b5a486491f8413146e06941b4855514c62ab427282670f1a27b43898215105604d2021c009041a01a4021806d142e0c6437687910ec21f3c033406d801201a403685e50bd64dec3c287cf034901b60048d6f0f2e168c01c8d9923f255843c28a13209609b403892a080870024034804309a21d843c2904b22b6169c14b878d0e7a1454029404380d208a4187800901a2087c0c487808013033c081808303ee02d4308862d215a1e5c004814b10b21104021818108fa0af405a814b29b200fc10c8611215a1e6436c96fb038a16dca13828f04724cb4742807526620c6c0df4043816a184485687990db2052c93087970c5a216407196fb0c120bf415786d30f361cf43ac8225044201cc2ab827b038e0a6c3bb83a5092246bc09682d08013)) (q (ReplayFast.packedGroup 6 0x522005c003001202ac08780128013000c005800d015600240b6831d02aa47da004c00b001a06dc0cc816f0156001c001830f245a152c10f86eb209605dc33786af0de208540b5834f06a2002417d828f0126014c0088ed10e8200cc9e08cb88023106c1ec817502fe39444128ef90872123414084eb09a2125c0b1850f084a3f62006c00b000602e410f80f5001a00240c490e12d1a056c0428011032606f40ca8617022619ec72181c5068241d40ff9606802300340c480090172006c008939903e900460068009000602e400d822d0076155407a815b010a004410f946f04365a3401a90e1031248b42a586e90dd61cf435785e102d60a3c10287ed0ba217048428561252e37a2006c0b9000608b4003805900ba5034006801504060454215955b052a1bdc01d873d1cad0056916854b0dd605e4102866f085613ac28584d11c3a097a006c19f0426150418a400b8b3200349a184dd0f0a1e3c3c8904b0cde19c400580b9002a0164a068017119e2bf457c84eb2d21005e916955b0229005605c801b119e48b4027400b815600342cc800326861e44338878f0d4e1e1482584dd000e05840af80290026059401b82c302aa005c10f8175122632ec0bf843b069e556c00a8e51093e36dc70a8ef9051e0a6417d80e509960384421800b289e04bc71d90510d1e48b460990850cf2156c77d401780060034055801302aa3b44001821f006e05942cc93430f1e1a9c26e8161010e02ac003817100664c5c00b837b012a01da00bd3c1015616649a187910ce24c0c21d834f05360bec0518dcc8017002c91680cb177d004e0c4802c801b000c02d800d241e0482006c05b0b32001c00180b9045a004400d86fb009e0acc91691e10dda180c3c881e526a6134470e400bad660232003c00300f6001c00580b900c9002e003800300f60194009800300860b74003847d0016017402c84c9088e5304006400b81ce002492081892d1a0d0400540138006010c16e80e7002611f4264940d001249040c4968d088e01fc7074013800601ec0038064801b33fc21b92ce800f510400380030002003402f8ef4800f000c000800d045a017c016809102aa08b426e84db04e2025c29281568007000c05c80ba8007000c00380190085001e05d80130006007431380072482002405c80430036005c75b80b70115005e1a081fb00a9001e001801d0c4e004c02c805d000e4eec03c40078006001c00b401d85b608da00bc625007e08da003c05d00b2000c00980170856007400f800701fd007eb398237259e047c21b8cfe803b000c009801d00b202e402180e92762504c09c812500ae1edc09483bd263e3aea00ec16500463adc009c003028206240c7801d0176004c96782db0072189a00ec003011e006616c84a50285004e01f94c08007004c05d80b900860044001801f003a01f400c80091d760204a99401d8172010c00c8188800702ec00880b9008600ac00e80eb28de059402c940d00060bbc96b8021262e4c0c0198171286e20e2010c0bb00223aec05d80b9008600ac00e80eb28de016421a40038176000c0548660803b00940104013805602ec05c8043005e10e400e8089002500be0c480dc805700bc05d80b9008600ac00182ef05d2065c01e402f817602e4021851d029217f416d803b090208041778003005702e4ae1802b0cc100b69078ed0805705940114019899202ba008c0b9084a004402c85cf276e03d4b464011802210b421581450032166426886390f0a412c008842d01720134916802e802302e4026825d00ba0024008800f008a076c916802b0dda1e449a9811d155a1344016401183ca0524008401980220064212842b0082001c02490f919fe003c2c48175002e198a024c041157e002421680b9009a045c0174041817201b200cc1e5085a027a008c0b908ae0064ae08457003202e4026801104ba180c01584430ad6006a015d5ad0265006605c806d00ba004605c804d000e10b42158abf013e05142568443254e13543018d350f160324017400f820a004400c80b9001e00ac13989ae8057003c00484ef0312010477c4011802201a40d7800f008200640aa830300110046015804100220062015c599001e01040348049134a18f401587910ce2035408c903512d5012600c8599001e01040c887970cd618f40cd81ad018200aa020c069015500f62fe82bb0729006e05c801b008500be11a8b9a803700f405c802f0012006c00395c10b02010426882ad00964d4a020c03d0036001c25d81e50c0602e4ae08581171a13441569634803700ec2aa802f007a02e4004801900360104135806300920ab45d1858112f22e9200dc5990172111c2528451055a018c5c68c1501de478457f801b0c02174471480ec80c7166426e9343009701243c2829d170d01262cc842b09e6347a020cba703ca029c5cd403d807a00bc004819d04a206f4056801b09e60124095859b0696134c0cf903b0ba21d14389873d0d7e520cb1f85ef009500f6017800905b61294297803b055a155401e819d04a206f410785b909e603f410b855f04a617649ee8764807b02e4109402f8b9e02e4031809d005e01041ea85990312006426e843b268603d42c8828f052e1e3cb468185007a1a9c12c90511c7605840af8ccf0772331c0a49531112200ea020c0b90b9e002499d82db0222) (q (ReplayFast.packedGroup 3 0xcc3a1807f1c6e3fb473a8fef1bc200c47f4400582920024000864f0006002c2608005292a3d640a98155029e087ca0e81e3086a1c140c180611976014410a80472c19001600584c108ea130c23680091eb2115c04880370002193c05580070006055410f8005001a04040358ed91dd23ad40da83ab0862394470180c71d0d00360aa821f0996053c0a980371da232ec0bf81ff21e6037c11f85cd0502093ca6e8550800b05d40028027230d002e000864f015600dc04c8002801300dc000864f0156035400140018012002c05c806d0012002c00680030002001c08f817d02360522006c00b0172002402295c10222) (ReplayFast.packedGroup 2 0xf0006000432780ab0026000432780ab000e000c01b800901220014005800d01664c141e294af01ae0c9c080806e801b05d497f856280170014003800d1c3a002a006c0010c9e02ac0028009187a0242005c0050002193c055800702e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33929 : (runProg 6 (evenMask 217) (s33929,get4 s33929 0) p33929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h31 h32 h56 h64 h77 h78 h91 h96 h102 h109 h111 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33929 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4122,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z4950,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,Z5554,Z1986,Z1986⟩,⟨(R u57 Z2951 57),(R Z7080 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4368 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1173,(R Z5076 u102 102),Z1173,Z1173⟩,⟨(R Z2186 u122 122),Z5816,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3372,(R Z7405 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z461,(R (R Z4739 u78 78) u102 102),Z461,Z461⟩,⟨(R u32 Z1399 32),(R Z5216 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2456,(R Z6498 u31 31),Z2456,Z2456⟩,⟨Z3641,Z7504,Z3641,Z3641⟩⟩,⟨⟨Z748,(R (R Z4839 u78 78) u102 102),Z748,Z748⟩,⟨Z1765,Z5411,Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R (R Z6855 u31 31) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3866,(R Z7720 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z4972 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2028 u111 111),(R Z5657 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7140 u31 31),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z303,(R Z4474 u102 102),Z303,Z303⟩,⟨(R Z1229 u96 96),(R Z5101 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6066 u31 31),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3428,(R Z7429 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R Z540 u91 91),(R Z4759 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u77 Z1485 77),(R (R Z5251 u102 102) u112 112),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2575,Z6634,Z2575,Z2575⟩,⟨Z3689,(R Z7591 u30 30),Z3689,Z3689⟩⟩,⟨⟨Z864,(R Z4863 u78 78),Z864,Z864⟩,⟨Z1818,(R (R Z5453 u91 91) u102 102),Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z6933 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3974 u78 78),(R Z7755 u30 30),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4246,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,Z5007,Z1113,Z1113⟩,⟨Z2083,(R (R Z5691 u102 102) u112 112),Z2083,Z2083⟩,⟨Z3199,(R (R Z7192 u16 16) u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z340 4),Z4554,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),Z5139,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 Z2282 124),(R Z6306 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3530,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z583 68),(R Z4782 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5296 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2635,(R Z6710 u64 64),Z2635,Z2635⟩,⟨Z3759,(R (R Z7651 u30 30) u64 64),Z3759,Z3759⟩⟩,⟨⟨Z915,(R Z4897 u78 78),Z915,Z915⟩,⟨(R u68 Z1859 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z6995 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4007 u78 78),(R (R Z7793 u31 31) u64 64),(R Z4007 u78 78),(R Z4007 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨Z2149,(R Z5737 u112 112),Z2149,Z2149⟩,⟨(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z7259 u31 31),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4666 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,Z5181,Z1325,Z1325⟩,⟨Z2366,Z6394,Z2366,Z2366⟩,⟨Z3586,(R Z7474 u16 16),Z3586,Z3586⟩⟩,⟨⟨(R (R (R Z676 u13 13) u16 16) u30 30),(R (R Z4804 u78 78) u91 91),(R (R (R Z676 u13 13) u16 16) u30 30),(R (R (R Z676 u13 13) u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z5353 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2700 124),(R Z6791 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3823,(R Z7677 u64 64),Z3823,Z3823⟩⟩,⟨⟨Z970,Z4923,Z970,Z970⟩,⟨Z1933,(R Z5530 u102 102),Z1933,Z1933⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z7033 u64 64),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩,⟨(R Z4044 u78 78),Z7833,(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4134,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z4955 u91 91),Z1023,Z1023⟩,⟨Z2000,(R Z5567 u112 112),Z2000,Z2000⟩,⟨(R u57 Z2955 57),Z7112,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z248,Z4382,Z248,Z248⟩,⟨Z1179,(R Z5081 u112 112),Z1179,Z1179⟩,⟨Z2194,(R Z5845 u112 112),Z2194,Z2194⟩,⟨Z3380,(R Z7412 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4744 u78 78) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u124 Z1435 124),(R Z5223 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z6533 u30 30) u31 31),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3651,Z7514,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4844 u78 78) u102 102),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1788,(R Z5421 u91 91),Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z6871 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3875,(R (R Z7733 u30 30) u31 31),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z4978,Z1076,Z1076⟩,⟨(R u56 Z2033 56),(R (R Z5665 u102 102) u112 112),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7146,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z315,(R Z4510 u102 102),Z315,Z315⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5108 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6134 u31 31),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3458,(R (R Z7433 u16 16) u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z545 u91 91),(R Z4766 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1533,Z5263,Z1533,Z1533⟩,⟨Z2583,Z6654,Z2583,Z2583⟩,⟨Z3710,(R (R Z7602 u31 31) u111 111),Z3710,Z3710⟩⟩,⟨⟨Z887,(R Z4870 u78 78),Z887,Z887⟩,⟨(R u4 Z1828 4),(R Z5458 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R (R Z6937 u16 16) u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3980 u78 78),(R (R Z7762 u30 30) u64 64),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4258,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,Z5015,Z1117,Z1117⟩,⟨(R u121 Z2117 121),(R Z5707 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7197 u16 16),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z353 4),Z4570,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,Z5148,Z1296,Z1296⟩,⟨(R u109 (R u77 Z2328 77) 109),(R Z6322 u16 16),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3536,(R (R Z7455 u16 16) u31 31),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4787 u78 78) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5306,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,(R Z6749 u16 16),Z2649,Z2649⟩,⟨Z3763,(R Z7656 u31 31),Z3763,Z3763⟩⟩,⟨⟨Z935,(R Z4906 u91 91),Z935,Z935⟩,⟨(R u68 Z1864 68),(R Z5494 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z7004 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z4013 u78 78),(R Z7805 u111 111),(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4326 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1151 u31 31),(R Z5058 u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2159,(R Z5754 u112 112),Z2159,Z2159⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7269 u111 111),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u122 122),Z5194,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z6414 u31 31),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3594,(R (R Z7478 u16 16) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z726 u13 13) u16 16) u31 31),(R (R Z4811 u78 78) u91 91),(R (R (R Z726 u13 13) u16 16) u31 31),(R (R (R Z726 u13 13) u16 16) u31 31)⟩,⟨Z1712,(R Z5362 u102 102),Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6823,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3829,(R (R Z7696 u30 30) u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u4 Z980 4),(R Z4930 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R Z5535 u112 112),Z1942,Z1942⟩,⟨(R u57 Z2917 57),(R Z7052 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4074 u102 102),(R Z7839 u64 64),(R Z4074 u102 102),(R Z4074 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),(R Z4960 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,Z5575,Z2007,Z2007⟩,⟨(R u57 Z3012 57),Z7124,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z257,(R Z4396 u112 112),Z257,Z257⟩,⟨(R u32 Z1184 32),(R (R Z5090 u91 91) u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨Z3386,(R (R Z7420 u16 16) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z503,(R Z4750 u78 78),Z503,Z503⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5228 u112 112),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6562 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3674,(R Z7563 u64 64),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),(R Z4850 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z5426 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2751 117),(R Z6883 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3879,(R (R (R Z7738 u30 30) u31 31) u111 111),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4199,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R (R Z4995 u102 102) u112 112),Z1099,Z1099⟩,⟨(R u56 Z2050 56),(R Z5671 u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3158,Z7159,Z3158,Z3158⟩⟩,⟨⟨Z327,Z4520,Z327,Z327⟩,⟨(R u57 Z1242 57),(R Z5128 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R Z6194 u30 30),Z2249,Z2249⟩,⟨Z3488,(R (R Z7441 u16 16) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z555 4),(R Z4770 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5271,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2602,Z6666,Z2602,Z2602⟩,⟨Z3719,Z7637,Z3719,Z3719⟩⟩,⟨⟨Z897,(R (R Z4883 u78 78) u112 112),Z897,Z897⟩,⟨(R u4 Z1836 4),(R (R Z5466 u91 91) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6942 u16 16),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨(R Z3988 u78 78),(R (R Z7768 u30 30) u64 64),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4270,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,(R Z5022 u112 112),Z1121,Z1121⟩,⟨(R u121 Z2125 121),(R Z5718 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3232 u64 64),(R (R Z7201 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4596 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),(R Z5158 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2348,(R (R Z6338 u16 16) u111 111),Z2348,Z2348⟩,⟨Z3563,(R (R (R Z7460 u16 16) u31 31) u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4792 u78 78) u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R Z5326 u91 91),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2663 u123 123),(R Z6781 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3782,Z7663,Z3782,Z3782⟩⟩,⟨⟨Z947,Z4911,Z947,Z947⟩,⟨(R Z1893 u45 45),(R Z5502 u91 91),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u117 Z2847 117),Z7010,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R (R Z4022 u78 78) u112 112),(R Z7814 u64 64),(R (R Z4022 u78 78) u112 112),(R (R Z4022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4336 u91 91),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1158,Z5063,Z1158,Z1158⟩,⟨Z2166,(R Z5772 u112 112),Z2166,Z2166⟩,⟨Z3339,(R Z7280 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),Z4706,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1343,(R Z5201 u112 112),Z1343,Z1343⟩,⟨Z2409,(R Z6454 u30 30),Z2409,Z2409⟩,⟨Z3614,(R (R Z7483 u16 16) u111 111),Z3614,Z3614⟩⟩,⟨⟨(R u77 Z732 77),(R Z4816 u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1736,(R Z5375 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2725 53),(R (R Z6839 u30 30) u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3833,(R (R Z7702 u31 31) u111 111),Z3833,Z3833⟩⟩,⟨⟨(R u4 Z989 4),Z4938,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z5541,Z1948,Z1948⟩,⟨(R u57 Z2922 57),(R Z7071 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4094 u112 112),(R Z7851 u64 64),(R Z4094 u112 112),(R Z4094 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z4967 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2024 u111 111),Z5586,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u124 Z3095 124),(R (R Z7134 u30 30) u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4416,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z5095 u91 91) u112 112),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨Z3422,(R (R Z7424 u16 16) u30 30),Z3422,Z3422⟩⟩,⟨⟨Z517,(R Z4754 u78 78),Z517,Z517⟩,⟨(R (R Z1473 u13 13) u31 31),Z5234,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6594 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3682,Z7572,Z3682,Z3682⟩⟩,⟨⟨(R u65 Z849 65),(R Z4857 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R (R Z5445 u91 91) u102 102),Z1814,Z1814⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6910,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3883,(R (R Z7747 u30 30) u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4218,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1104,Z5002,Z1104,Z1104⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5678 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7172 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z332,Z4546,Z332,Z332⟩,⟨(R u121 Z1270 121),(R Z5133 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u60 60),(R Z6222 u111 111),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3501,(R (R Z7445 u16 16) u30 30),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z574 68),(R Z4775 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1593,(R Z5278 u112 112),Z1593,Z1593⟩,⟨(R Z2611 u122 122),Z6682,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3729,(R Z7646 u30 30),Z3729,Z3729⟩⟩,⟨⟨Z908,(R Z4889 u78 78),Z908,Z908⟩,⟨(R u68 Z1851 68),(R Z5475 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6964,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨(R Z3996 u78 78),(R (R Z7786 u31 31) u64 64),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4286 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,(R Z5040 u112 112),Z1125,Z1125⟩,⟨Z2141,Z5724,Z2141,Z2141⟩,⟨(R Z3237 u31 31),(R (R Z7248 u30 30) u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z377 68),Z4620,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5173 u112 112),Z1317,Z1317⟩,⟨Z2362,Z6358,Z2362,Z2362⟩,⟨Z3575,(R (R Z7467 u16 16) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R Z4799 u78 78) u91 91),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u1 Z1663 1),(R Z5333 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2672 56),(R Z6785 u16 16),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3789,Z7673,Z3789,Z3789⟩⟩,⟨⟨Z966,Z4919,Z966,Z966⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5523 u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7026 u64 64),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,⟨(R Z4028 u78 78),(R Z7822 u64 64),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4350 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,Z5068,Z1163,Z1163⟩,⟨Z2177,(R Z5796 u112 112),Z2177,Z2177⟩,⟨Z3353,(R Z7398 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z446,(R Z4734 u78 78),Z446,Z446⟩,⟨(R Z1367 u31 31),(R Z5211 u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2419,Z6486,Z2419,Z2419⟩,⟨Z3618,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3618,Z3618⟩⟩,⟨⟨Z739,(R Z4821 u78 78),Z739,Z739⟩,⟨(R Z1761 u102 102),(R Z5398 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2732 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3840,Z7707,Z3840,Z3840⟩⟩,⟨⟨(R u68 Z1004 68),Z4943,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1979,Z5546,Z1979,Z1979⟩,⟨(R u121 Z2942 121),(R Z7076 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4124,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),Z4951,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1992,Z5557,Z1992,Z1992⟩,⟨(R u57 Z2952 57),(R (R Z7081 u16 16) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4374 u102 102),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1176,Z5077,Z1176,Z1176⟩,⟨(R Z2187 u122 122),(R Z5838 u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3373,(R Z7407 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z462,(R Z4740 u78 78),Z462,Z462⟩,⟨(R u32 Z1400 32),(R Z5217 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2459,Z6502,Z2459,Z2459⟩,⟨Z3642,Z7506,Z3642,Z3642⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4840 u78 78) u102 102),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1770,Z5417,Z1770,Z1770⟩,⟨(R u117 Z2740 117),Z6859,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3868,Z7723,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4170,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z4973,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),(R Z5661 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7142 u31 31) u111 111),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z304,(R (R Z4488 u102 102) u112 112),Z304,Z304⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5103 u102 102),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6098 u64 64),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3430,(R Z7430 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z541,(R (R Z4761 u78 78) u112 112),Z541,Z541⟩,⟨(R u77 Z1487 77),(R Z5257 u102 102),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2576,(R Z6642 u111 111),Z2576,Z2576⟩,⟨Z3691,(R (R Z7596 u30 30) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z879,(R Z4866 u78 78),Z879,Z879⟩,⟨(R u4 Z1822 4),(R Z5454 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z6934 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z3976 u78 78),(R (R Z7756 u30 30) u111 111),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4250,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R Z5692 u102 102) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3200,(R (R Z7193 u16 16) u31 31),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z341 4),(R Z4562 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R Z5141 u112 112),Z1288,Z1288⟩,⟨(R u124 Z2284 124),(R (R Z6310 u16 16) u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3531,(R (R Z7451 u16 16) u30 30),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z586 68),(R Z4783 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5297 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,(R Z6716 u16 16),Z2639,Z2639⟩,⟨Z3760,(R Z7652 u31 31),Z3760,Z3760⟩⟩,⟨⟨Z916,(R Z4903 u78 78),Z916,Z916⟩,⟨(R u68 Z1860 68),(R (R Z5489 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4008 u78 78),(R (R (R Z7795 u31 31) u64 64) u111 111),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4312,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1132,Z5050,Z1132,Z1132⟩,⟨Z2151,Z5742,Z2151,Z2151⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7260 u31 31),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4670 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1326,Z5182,Z1326,Z1326⟩,⟨Z2367,(R Z6398 u64 64),Z2367,Z2367⟩,⟨Z3589,(R Z7475 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4806 u78 78) u91 91) u112 112),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5354 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2701 124),(R (R Z6792 u16 16) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3826,(R Z7684 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R u4 Z973 4),(R Z4925 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z5531 u102 102),Z1935,Z1935⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7035 u64 64) u111 111),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩,⟨(R Z4046 u78 78),(R Z7834 u111 111),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4141 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z4956 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2001,(R Z5570 u112 112),Z2001,Z2001⟩,⟨(R u57 Z2956 57),(R Z7117 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z249,Z4385,Z249,Z249⟩,⟨Z1180,Z5082,Z1180,Z1180⟩,⟨Z2195,(R Z5846 u112 112),Z2195,Z2195⟩,⟨Z3382,(R (R Z7413 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z491 u78 78),(R Z4745 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u124 Z1436 124),Z5224,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6534 u30 30) u31 31),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3663,(R (R Z7522 u30 30) u31 31),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4847 u78 78) u102 102),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1790,(R Z5422 u91 91),Z1790,Z1790⟩,⟨(R u117 Z2745 117),(R Z6873 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3876,(R (R Z7735 u30 30) u31 31),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R Z4991 u102 102),Z1079,Z1079⟩,⟨(R u56 Z2038 56),(R Z5666 u102 102),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7148,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z316,(R Z4512 u102 102),Z316,Z316⟩,⟨(R (R Z1234 u96 96) u120 120),Z5109,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨Z3460,(R (R Z7434 u16 16) u30 30),Z3460,Z3460⟩⟩,⟨⟨Z546,(R Z4767 u78 78),Z546,Z546⟩,⟨Z1535,Z5266,Z1535,Z1535⟩,⟨Z2585,Z6655,Z2585,Z2585⟩,⟨Z3712,(R (R Z7604 u31 31) u64 64),Z3712,Z3712⟩⟩,⟨⟨Z888,(R Z4871 u78 78),Z888,Z888⟩,⟨(R u4 Z1831 4),(R Z5459 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),(R Z6938 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z3982 u78 78),(R (R Z7765 u30 30) u64 64),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4265 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,Z5016,Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z5708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7198 u16 16),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),Z4582,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5150 u112 112),Z1302,Z1302⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z6326 u16 16),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3538,(R (R Z7456 u16 16) u31 31),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z592 68),(R Z4788 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),Z5312,(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32)⟩,⟨Z2658,(R Z6761 u111 111),Z2658,Z2658⟩,⟨Z3776,(R (R Z7657 u31 31) u111 111),Z3776,Z3776⟩⟩,⟨⟨Z938,Z4907,Z938,Z938⟩,⟨Z1871,(R Z5497 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2844 117),(R (R Z7006 u31 31) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨(R Z4014 u78 78),(R Z7807 u64 64),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4328 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1153 u31 31),Z5059,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2161,Z5756,Z2161,Z2161⟩,⟨Z3331,(R Z7275 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z422 65),Z4691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u122 122),(R Z5196 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2406,(R Z6446 u64 64),Z2406,Z2406⟩,⟨Z3595,(R Z7479 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z728 u13 13) u16 16) u31 31),(R (R Z4812 u78 78) u91 91),(R (R (R Z728 u13 13) u16 16) u31 31),(R (R (R Z728 u13 13) u16 16) u31 31)⟩,⟨Z1724,Z5364,Z1724,Z1724⟩,⟨(R u53 Z2722 53),Z6825,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3830,(R Z7697 u31 31),Z3830,Z3830⟩⟩,⟨⟨(R u4 Z984 4),Z4935,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨(R u57 Z2918 57),(R Z7068 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4080,(R (R Z7841 u64 64) u111 111),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z4961 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2009,Z5576,Z2009,Z2009⟩,⟨(R u57 Z3013 57),Z7126,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4398,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u56 Z1186 56),(R Z5091 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2207,(R Z5970 u16 16),Z2207,Z2207⟩,⟨Z3413,(R Z7421 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z512,(R Z4751 u78 78),Z512,Z512⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z5229,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6566 u30 30) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3675,Z7567,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5429 u91 91),Z1805,Z1805⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6886 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3880,(R (R Z7739 u30 30) u31 31),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4997 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2052,(R (R Z5673 u102 102) u112 112),Z2052,Z2052⟩,⟨(R Z3179 u64 64),(R Z7162 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z328,(R Z4526 u112 112),Z328,Z328⟩,⟨(R u57 Z1248 57),(R Z5129 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2264,(R Z6198 u31 31),Z2264,Z2264⟩,⟨Z3489,(R Z7442 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4772 u78 78) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5272,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2607 u122 122),(R Z6670 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3725,Z7641,Z3725,Z3725⟩⟩,⟨⟨Z899,(R (R Z4884 u78 78) u112 112),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z5471 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R (R Z6943 u16 16) u111 111),Z2806,Z2806⟩,⟨(R (R Z3990 u78 78) u91 91),(R (R Z7779 u31 31) u111 111),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4272,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1122,Z5027,Z1122,Z1122⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5719,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7229 u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4604,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1313 u30 30),Z5159,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2359,(R Z6342 u16 16),Z2359,Z2359⟩,⟨Z3566,(R Z7462 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4794 u78 78),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R Z5328 u102 102),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨(R Z2665 u123 123),(R Z6782 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3784,Z7665,Z3784,Z3784⟩⟩,⟨⟨Z950,Z4912,Z950,Z950⟩,⟨(R u117 Z1909 117),(R Z5508 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R Z7013 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7818,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R (R Z4342 u91 91) u112 112),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨Z2169,(R Z5773 u112 112),Z2169,Z2169⟩,⟨Z3341,(R Z7287 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4708,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1349,Z5207,Z1349,Z1349⟩,⟨Z2410,(R Z6458 u31 31),Z2410,Z2410⟩,⟨Z3615,(R Z7484 u16 16),Z3615,Z3615⟩⟩,⟨⟨(R u77 Z733 77),(R Z4817 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1738,Z5381,Z1738,Z1738⟩,⟨(R u53 Z2726 53),(R Z6840 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3835,(R Z7703 u31 31),Z3835,Z3835⟩⟩,⟨⟨(R u4 Z990 4),(R Z4940 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,Z5542,Z1949,Z1949⟩,⟨(R u57 Z2927 57),(R (R Z7072 u16 16) u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),Z4968,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2025 u111 111),(R Z5653 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u124 Z3096 124),(R (R Z7136 u30 30) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z281,Z4418,Z281,Z281⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z5096 u91 91),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨Z3424,(R (R Z7425 u16 16) u31 31),Z3424,Z3424⟩⟩,⟨⟨Z523,(R (R Z4756 u78 78) u102 102),Z523,Z523⟩,⟨Z1474,(R Z5247 u102 102),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3683,Z7576,Z3683,Z3683⟩⟩,⟨⟨(R u65 Z851 65),(R Z4858 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1815,Z1815⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6913,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3884,(R Z7748 u30 30),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4220,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,Z5003,Z1107,Z1107⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5679 u102 102),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R Z3183 u30 30),(R Z7188 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z333,Z4548,Z333,Z333⟩,⟨(R u121 Z1271 121),(R Z5136 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2271 124),(R Z6294 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3503,(R (R Z7447 u16 16) u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4777 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1594,Z5283,Z1594,Z1594⟩,⟨Z2613,Z6693,Z2613,Z2613⟩,⟨Z3732,(R Z7647 u30 30),Z3732,Z3732⟩⟩,⟨⟨Z911,(R Z4892 u78 78),Z911,Z911⟩,⟨(R u68 Z1853 68),(R Z5476 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6970 u64 64),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨(R (R Z4002 u78 78) u102 102),(R (R Z7788 u31 31) u111 111),(R (R Z4002 u78 78) u102 102),(R (R Z4002 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,(R Z5041 u112 112),Z1126,Z1126⟩,⟨Z2143,(R Z5732 u112 112),Z2143,Z2143⟩,⟨Z3246,(R Z7251 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z378 68),(R Z4652 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1319,(R Z5176 u112 112),Z1319,Z1319⟩,⟨Z2363,(R Z6362 u30 30),Z2363,Z2363⟩,⟨Z3577,(R Z7468 u16 16),Z3577,Z3577⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z4801 u78 78) u91 91) u102 102),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u1 Z1668 1),Z5335,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2678 56),(R Z6787 u16 16),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3801,Z7674,Z3801,Z3801⟩⟩,⟨⟨(R Z967 u91 91),Z4920,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5525 u102 102) u112 112),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7028 u111 111),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,⟨(R Z4030 u78 78),(R Z7824 u111 111),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4352 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,Z5071,Z1164,Z1164⟩,⟨Z2180,(R Z5797 u112 112),Z2180,Z2180⟩,⟨Z3355,(R Z7399 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z452,(R Z4735 u78 78),Z452,Z452⟩,⟨Z1394,(R Z5212 u91 91),Z1394,Z1394⟩,⟨Z2420,(R Z6489 u64 64),Z2420,Z2420⟩,⟨Z3619,(R (R Z7488 u16 16) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u77 Z742 77),(R Z4824 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1762,(R Z5401 u112 112),Z1762,Z1762⟩,⟨(R u53 Z2735 53),(R Z6850 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3841,Z7708,Z3841,Z3841⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4945 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,Z5550,Z1981,Z1981⟩,⟨(R u121 Z2943 121),(R Z7077 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4126,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z4952 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,Z5558,Z1995,Z1995⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4376 u102 102),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1177,Z5078,Z1177,Z1177⟩,⟨Z2189,(R Z5841 u112 112),Z2189,Z2189⟩,⟨Z3375,(R Z7409 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z464,(R Z4741 u78 78),Z464,Z464⟩,⟨(R u32 Z1406 32),(R Z5220 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2465,Z6510,Z2465,Z2465⟩,⟨Z3644,Z7508,Z3644,Z3644⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4842 u78 78) u102 102) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R (R Z5419 u91 91) u102 102),Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z6860 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3873,Z7728,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4182,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z4974,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z5662 u102 102),Z2030,Z2030⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7143 u31 31),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z306,(R Z4506 u102 102),Z306,Z306⟩,⟨(R Z1231 u120 120),Z5105,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2239 u123 123),(R Z6110 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3452,(R (R Z7431 u16 16) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R Z543 u91 91),(R Z4762 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1495 u125 125),Z5259,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2581,(R Z6650 u64 64),Z2581,Z2581⟩,⟨Z3707,(R Z7599 u31 31),Z3707,Z3707⟩⟩,⟨⟨Z882,(R Z4867 u78 78),Z882,Z882⟩,⟨(R u4 Z1825 4),(R Z5455 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z6935 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z3977 u78 78),(R Z7757 u30 30),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4252,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5011,Z1115,Z1115⟩,⟨(R u121 Z2112 121),(R Z5696 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3204,(R Z7195 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z346 4),(R Z4564 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1290,Z5142,Z1290,Z1290⟩,⟨(R Z2290 u112 112),(R (R Z6314 u16 16) u31 31),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3533,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3533,Z3533⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4784 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5301,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2645,Z6734,Z2645,Z2645⟩,⟨Z3761,(R Z7654 u31 31),Z3761,Z3761⟩⟩,⟨⟨Z917,Z4904,Z917,Z917⟩,⟨(R u68 Z1862 68),(R (R Z5492 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4010 u78 78),Z7797,(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4314 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z5056,Z1135,Z1135⟩,⟨Z2154,Z5745,Z2154,Z2154⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z7262 u31 31) u111 111),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4672 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5186,Z1331,Z1331⟩,⟨Z2368,Z6402,Z2368,Z2368⟩,⟨Z3591,(R (R Z7476 u16 16) u111 111),Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R Z4807 u78 78) u91 91),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5356 u102 102) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2706 124),(R Z6819 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3827,(R (R Z7688 u30 30) u31 31),Z3827,Z3827⟩⟩,⟨⟨(R u4 Z976 4),Z4926,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z5532,Z1937,Z1937⟩,⟨(R u57 Z2914 57),(R Z7038 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4048 u78 78),(R Z7836 u64 64),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z4957 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2002,(R Z5571 u112 112),Z2002,Z2002⟩,⟨(R u57 Z3010 57),Z7120,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z250,Z4387,Z250,Z250⟩,⟨Z1181,Z5087,Z1181,Z1181⟩,⟨Z2196,(R Z5852 u112 112),Z2196,Z2196⟩,⟨Z3384,(R (R Z7414 u16 16) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R Z492 u78 78),(R Z4746 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5225,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6545 u30 30),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3671,(R Z7525 u30 30),Z3671,Z3671⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4848 u78 78) u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1796,(R (R Z5424 u91 91) u112 112),Z1796,Z1796⟩,⟨(R u117 Z2747 117),(R Z6878 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3877,(R (R Z7736 u30 30) u31 31),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4197,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z4992 u102 102),Z1088,Z1088⟩,⟨(R u56 Z2044 56),(R Z5667 u102 102),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7150,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z322,Z4514,Z322,Z322⟩,⟨Z1235,Z5110,Z1235,Z1235⟩,⟨Z2243,(R Z6174 u16 16),Z2243,Z2243⟩,⟨Z3462,(R (R Z7435 u16 16) u31 31),Z3462,Z3462⟩⟩,⟨⟨(R u4 Z548 4),(R Z4768 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1544,Z5268,Z1544,Z1544⟩,⟨Z2598,(R Z6661 u111 111),Z2598,Z2598⟩,⟨Z3713,(R Z7620 u111 111),Z3713,Z3713⟩⟩,⟨⟨Z890,(R Z4874 u78 78),Z890,Z890⟩,⟨(R u4 Z1833 4),(R Z5462 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),(R Z6940 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z3984 u78 78),(R (R Z7766 u30 30) u111 111),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4266 u102 102),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1119,Z5019,Z1119,Z1119⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5710 u112 112),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3209 u122 122) u125 125),(R (R Z7199 u16 16) u111 111),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),Z4586,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1309 u30 30),Z5151,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u109 (R u77 Z2339 77) 109),(R Z6330 u16 16),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨Z3539,(R (R Z7457 u16 16) u31 31),Z3539,Z3539⟩⟩,⟨⟨(R u77 Z637 77),(R Z4789 u78 78),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z5320 u91 91) u112 112),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2660 u123 123),(R Z6779 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3778,(R (R Z7659 u31 31) u64 64),Z3778,Z3778⟩⟩,⟨⟨Z940,(R Z4909 u102 102),Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z5498 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2845 117),(R (R Z7008 u31 31) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z4015 u78 78),(R Z7809 u111 111),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨Z175,(R Z4330 u91 91),Z175,Z175⟩,⟨(R Z1154 u31 31),(R Z5061 u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2163,(R Z5768 u112 112),Z2163,Z2163⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4692,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1339 u122 122),Z5198,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2407,Z6450,Z2407,Z2407⟩,⟨Z3596,(R (R Z7480 u16 16) u111 111),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z729 u13 13) u16 16) u31 31),(R (R Z4814 u78 78) u102 102),(R (R (R Z729 u13 13) u16 16) u31 31),(R (R (R Z729 u13 13) u16 16) u31 31)⟩,⟨Z1729,(R Z5366 u112 112),Z1729,Z1729⟩,⟨(R u53 Z2723 53),(R Z6828 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3831,(R Z7699 u31 31),Z3831,Z3831⟩⟩,⟨⟨(R u4 Z986 4),Z4936,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1946,Z5537,Z1946,Z1946⟩,⟨(R u57 Z2920 57),(R Z7069 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z4082,(R Z7845 u64 64),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4964 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2010,Z5579,Z2010,Z2010⟩,⟨(R u57 Z3014 57),(R (R Z7128 u30 30) u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4402,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z5092 u91 91),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2209,Z5981,Z2209,Z2209⟩,⟨Z3415,(R (R Z7422 u16 16) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z514,(R Z4752 u78 78),Z514,Z514⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),Z5230,(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6570 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3677,(R Z7568 u30 30),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R Z4853 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R (R Z5443 u91 91) u102 102),Z1808,Z1808⟩,⟨Z2753,(R Z6902 u16 16),Z2753,Z2753⟩,⟨Z3881,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4212,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5000 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z5674 u102 102),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7168,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z329,(R Z4528 u112 112),Z329,Z329⟩,⟨(R u57 Z1250 57),(R (R Z5131 u102 102) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2266 u60 60),Z6206,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3495,(R (R Z7443 u16 16) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z561 4),(R Z4773 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1551 u78 78),Z5275,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2608 u122 122),Z6673,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3726,(R (R Z7643 u30 30) u31 31),Z3726,Z3726⟩⟩,⟨⟨Z901,(R (R Z4887 u78 78) u112 112),Z901,Z901⟩,⟨(R u4 Z1838 4),(R Z5472 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6944 u16 16),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7784 u31 31) u111 111),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4274,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,Z5028,Z1123,Z1123⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5720,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7232,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4614,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,Z5164,Z1315,Z1315⟩,⟨Z2360,(R (R Z6346 u16 16) u64 64),Z2360,Z2360⟩,⟨Z3568,(R Z7464 u16 16),Z3568,Z3568⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4797 u78 78),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5329,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z6783 u16 16) u30 30),Z2666,Z2666⟩,⟨Z3786,(R Z7666 u64 64),Z3786,Z3786⟩⟩,⟨⟨Z956,(R Z4914 u112 112),Z956,Z956⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5521 u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u56 Z2865 56),(R Z7021 u64 64),(R u56 Z2865 56),(R u56 Z2865 56)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7819,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4344 u91 91) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R Z5066 u112 112),Z1161,Z1161⟩,⟨Z2173,Z5778,Z2173,Z2173⟩,⟨Z3351,(R Z7289 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4730,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1363 u31 31),(R Z5208 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2411,Z6462,Z2411,Z2411⟩,⟨Z3616,(R (R Z7485 u16 16) u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4819 u78 78) u112 112),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1746,(R Z5383 u112 112),Z1746,Z1746⟩,⟨(R u53 Z2728 53),(R Z6842 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3837,(R (R Z7704 u31 31) u64 64),Z3837,Z3837⟩⟩,⟨⟨(R u68 Z999 68),Z4941,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1950,(R Z5544 u112 112),Z1950,Z1950⟩,⟨(R u57 Z2928 57),(R (R Z7073 u16 16) u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4162 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z4969,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R Z5654 u102 102),Z2026,Z2026⟩,⟨(R u124 Z3097 124),(R Z7137 u31 31),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z301,Z4420,Z301,Z301⟩,⟨Z1209,(R Z5097 u91 91),Z1209,Z1209⟩,⟨Z2224,(R Z6026 u64 64),Z2224,Z2224⟩,⟨Z3425,(R Z7426 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z526,(R Z4757 u78 78),Z526,Z526⟩,⟨(R u77 Z1476 77),(R Z5248 u102 102),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3684,Z7586,Z3684,Z3684⟩⟩,⟨⟨(R u65 Z854 65),(R Z4859 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R (R Z5448 u91 91) u102 102),Z1816,Z1816⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6914 u111 111),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3885,(R (R Z7753 u30 30) u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4230,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z5005 u112 112),Z1108,Z1108⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5687 u102 102) u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7190 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z334,Z4550,Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5137 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2276 124),(R Z6298 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3527,(R (R Z7448 u16 16) u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z580 68),(R Z4778 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1595,(R Z5292 u112 112),Z1595,Z1595⟩,⟨Z2623,(R Z6702 u111 111),Z2623,Z2623⟩,⟨Z3756,(R (R Z7649 u30 30) u111 111),Z3756,Z3756⟩⟩,⟨⟨Z913,(R Z4893 u78 78),Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z5479 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z6976,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4004 u78 78) u102 102),(R (R Z7790 u31 31) u64 64),(R (R Z4004 u78 78) u102 102),(R (R Z4004 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4294,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,Z5045,Z1127,Z1127⟩,⟨Z2145,(R Z5733 u112 112),Z2145,Z2145⟩,⟨(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R Z7254 u30 30) u111 111),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4654 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1320,(R Z5177 u112 112),Z1320,Z1320⟩,⟨Z2364,(R Z6366 u31 31),Z2364,Z2364⟩,⟨Z3583,(R Z7470 u16 16),Z3583,Z3583⟩⟩,⟨⟨Z670,(R (R Z4802 u78 78) u91 91),Z670,Z670⟩,⟨(R u65 Z1689 65),Z5339,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2679 56),(R Z6789 u16 16),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3803,(R Z7675 u111 111),Z3803,Z3803⟩⟩,⟨⟨(R Z968 u91 91),Z4921,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1928,(R Z5526 u102 102),Z1928,Z1928⟩,⟨(R u56 Z2882 56),(R Z7030 u64 64),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z4032 u78 78),(R Z7827 u111 111),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4362 u91 91),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1165,Z5072,Z1165,Z1165⟩,⟨(R Z2183 u122 122),(R Z5800 u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3357,(R (R Z7401 u16 16) u30 30),Z3357,Z3357⟩⟩,⟨⟨Z456,(R (R Z4736 u78 78) u91 91),Z456,Z456⟩,⟨(R u32 Z1395 32),(R Z5213 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2421,(R Z6490 u64 64),Z2421,Z2421⟩,⟨Z3620,(R Z7502 u30 30),Z3620,Z3620⟩⟩,⟨⟨(R u77 Z743 77),(R Z4825 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1763 u102 102),(R Z5402 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2736 53),(R Z6851 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3854,Z7710,Z3854,Z3854⟩⟩,⟨⟨(R u68 Z1008 68),Z4946,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,(R Z5552 u112 112),Z1982,Z1982⟩,⟨(R u121 Z2944 121),(R Z7078 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R Z4954 u91 91) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1998,(R Z5566 u112 112),Z1998,Z1998⟩,⟨(R u57 Z2954 57),Z7093,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z228,Z4380,Z228,Z228⟩,⟨Z1178,Z5079,Z1178,Z1178⟩,⟨Z2190,(R Z5842 u112 112),Z2190,Z2190⟩,⟨Z3376,(R (R Z7410 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z487 u78 78),(R Z4742 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1418 u60 60),(R Z5221 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2475 u64 64),Z6526,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3647,(R Z7511 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4843 u78 78) u102 102),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1787,(R Z5420 u91 91),Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R Z6862 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3874,(R Z7729 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z4977,Z1070,Z1070⟩,⟨Z2032,(R Z5663 u102 102),Z2032,Z2032⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7144 u31 31) u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z310,(R Z4508 u102 102),Z310,Z310⟩,⟨(R (R Z1232 u96 96) u120 120),Z5106,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6122,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3456,(R Z7432 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R Z544 u91 91),(R Z4763 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1531,(R Z5261 u112 112),Z1531,Z1531⟩,⟨Z2582,Z6653,Z2582,Z2582⟩,⟨Z3708,(R Z7600 u31 31),Z3708,Z3708⟩⟩,⟨⟨Z885,(R (R Z4869 u78 78) u112 112),Z885,Z885⟩,⟨(R u4 Z1827 4),(R (R Z5457 u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R (R Z6936 u16 16) u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z3978 u78 78),(R (R Z7758 u30 30) u64 64),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z5014 u112 112),Z1116,Z1116⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5701 u102 102),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7196 u16 16),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z347 4),Z4566,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1291,Z5147,Z1291,Z1291⟩,⟨(R u109 Z2326 109),(R Z6318 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3534,(R (R Z7453 u16 16) u31 31),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z589 68),(R Z4785 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1603 u96 96),Z5302,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2646,Z6740,Z2646,Z2646⟩,⟨Z3762,(R Z7655 u31 31),Z3762,Z3762⟩⟩,⟨⟨Z926,Z4905,Z926,Z926⟩,⟨(R u68 Z1863 68),(R (R Z5493 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),(R Z7003 u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4012 u78 78),(R Z7800 u111 111),(R Z4012 u78 78),(R Z4012 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4322 u91 91) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1150 u31 31),Z5057,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2157,Z5752,Z2157,Z2157⟩,⟨(R u124 Z3291 124),(R (R Z7264 u31 31) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4686,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1336 u122 122),(R Z5193 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u109 Z2380 109),(R Z6410 u30 30),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3593,(R Z7477 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z723,(R (R Z4808 u78 78) u91 91),Z723,Z723⟩,⟨Z1706,(R Z5358 u102 102),Z1706,Z1706⟩,⟨(R Z2715 u120 120),Z6821,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3828,(R Z7691 u30 30),Z3828,Z3828⟩⟩,⟨⟨(R u4 Z978 4),Z4927,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z5533,Z1939,Z1939⟩,⟨(R u57 Z2916 57),(R Z7050 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4058,(R Z7837 u111 111),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4143 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z4959 u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,Z5572,Z2004,Z2004⟩,⟨(R u57 Z3011 57),Z7123,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z251,Z4388,Z251,Z251⟩,⟨Z1182,(R Z5088 u91 91),Z1182,Z1182⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨Z3385,(R Z7417 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4749 u78 78),Z493,Z493⟩,⟨Z1447,Z5226,Z1447,Z1447⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6546 u30 30),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3672,(R (R Z7530 u30 30) u64 64),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4849 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1802,(R Z5425 u91 91),Z1802,Z1802⟩,⟨(R u117 Z2748 117),(R Z6880 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3878,(R (R Z7737 u30 30) u31 31),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4198,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),(R Z4993 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2047 56),(R Z5670 u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z323,Z4518,Z323,Z323⟩,⟨(R u57 Z1239 57),(R Z5127 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z6186,Z2247,Z2247⟩,⟨Z3465,(R Z7438 u16 16),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4769 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5270 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2599,(R Z6662 u111 111),Z2599,Z2599⟩,⟨Z3715,(R Z7634 u31 31),Z3715,Z3715⟩⟩,⟨⟨Z895,(R Z4875 u78 78),Z895,Z895⟩,⟨(R u4 Z1834 4),(R Z5463 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),(R Z6941 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z3986 u78 78),(R (R (R Z7767 u30 30) u64 64) u111 111),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4267 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1120,Z5020,Z1120,Z1120⟩,⟨(R u121 Z2123 121),Z5716,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,(R Z7200 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z366 68),(R Z4594 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),Z5156,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6334 u16 16),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3540,(R (R (R Z7458 u16 16) u31 31) u111 111),Z3540,Z3540⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z4790 u78 78),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R Z5321 u91 91),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2661 u123 123),(R Z6780 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3780,Z7661,Z3780,Z3780⟩⟩,⟨⟨Z941,Z4910,Z941,Z941⟩,⟨(R u53 Z1887 53),(R Z5501 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2846 117),Z7009,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨(R Z4016 u78 78),(R Z7812 u111 111),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4334 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,Z5062,Z1157,Z1157⟩,⟨Z2164,(R Z5769 u112 112),Z2164,Z2164⟩,⟨Z3337,Z7279,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u122 122),Z5199,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2408,(R Z6453 u30 30),Z2408,Z2408⟩,⟨Z3613,(R (R Z7482 u16 16) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R Z4815 u78 78),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨Z1734,Z5372,Z1734,Z1734⟩,⟨(R u53 Z2724 53),Z6831,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3832,(R Z7700 u31 31),Z3832,Z3832⟩⟩,⟨⟨(R u4 Z987 4),(R Z4937 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,Z5540,Z1947,Z1947⟩,⟨(R u57 Z2921 57),(R Z7070 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4088,(R (R Z7850 u64 64) u111 111),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R Z4965 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2013,Z5580,Z2013,Z2013⟩,⟨(R u57 Z3015 57),(R Z7131 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4414,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z5093 u91 91),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2210,Z5983,Z2210,Z2210⟩,⟨Z3417,(R Z7423 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z515,(R (R Z4753 u78 78) u91 91),Z515,Z515⟩,⟨(R (R Z1472 u13 13) u30 30),Z5233,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6589 u31 31) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3680,(R Z7569 u31 31),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z845 65),(R Z4854 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R (R Z5444 u91 91) u102 102),Z1813,Z1813⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6904,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨Z3882,(R Z7744 u30 30),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4214,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R Z5001 u102 102),Z1103,Z1103⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5675 u102 102),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7169 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z330,Z4536,Z330,Z330⟩,⟨(R u121 Z1268 121),(R Z5132 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2267 u60 60),Z6214,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3498,(R (R (R Z7444 u16 16) u30 30) u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z566 4),(R Z4774 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5276,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2610 u122 122),(R Z6678 u111 111),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3727,(R Z7644 u30 30),Z3727,Z3727⟩⟩,⟨⟨Z903,(R (R Z4888 u78 78) u112 112),Z903,Z903⟩,⟨(R u68 Z1848 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z6945 u16 16) u64 64),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨(R Z3994 u78 78),(R Z7785 u31 31),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4278,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,(R Z5036 u112 112),Z1124,Z1124⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7247 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4618,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5172 u112 112),Z1316,Z1316⟩,⟨Z2361,Z6354,Z2361,Z2361⟩,⟨Z3574,(R Z7466 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4798 u78 78),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1659,Z5331,Z1659,Z1659⟩,⟨(R u56 Z2667 56),(R (R Z6784 u16 16) u31 31),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3787,Z7667,Z3787,Z3787⟩⟩,⟨⟨(R Z964 u91 91),Z4915,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),(R Z5522 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 Z2878 56),Z7023,(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨(R Z4026 u78 78),(R Z7820 u111 111),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4346 u91 91),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1162,Z5067,Z1162,Z1162⟩,⟨Z2175,Z5782,Z2175,Z2175⟩,⟨Z3352,(R (R Z7291 u64 64) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z440,(R Z4733 u78 78),Z440,Z440⟩,⟨(R Z1364 u31 31),(R (R Z5210 u91 91) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2418,Z6474,Z2418,Z2418⟩,⟨Z3617,(R (R Z7486 u16 16) u111 111),Z3617,Z3617⟩⟩,⟨⟨Z737,(R Z4820 u78 78),Z737,Z737⟩,⟨(R Z1760 u102 102),Z5389,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2729 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3839,Z7706,Z3839,Z3839⟩⟩,⟨⟨(R u68 Z1002 68),Z4942,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,Z5545,Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R Z7074 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4166,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z4970,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2027 u111 111),(R (R Z5656 u102 102) u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u124 Z3098 124),(R Z7139 u31 31),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z302,(R Z4472 u102 102),Z302,Z302⟩,⟨Z1211,(R Z5100 u91 91),Z1211,Z1211⟩,⟨Z2230,(R Z6042 u16 16),Z2230,Z2230⟩,⟨Z3427,(R Z7428 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z532,(R Z4758 u78 78),Z532,Z532⟩,⟨(R u77 Z1479 77),(R Z5249 u102 102),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3686,(R (R Z7588 u30 30) u31 31),Z3686,Z3686⟩⟩,⟨⟨Z859,(R (R Z4861 u78 78) u112 112),Z859,Z859⟩,⟨Z1817,(R (R Z5452 u91 91) u102 102),Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R Z6916 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3886,(R Z7754 u30 30),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4234,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,Z5006,Z1110,Z1110⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z5688 u102 102) u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨Z3198,(R Z7191 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z335 4),Z4552,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2278 124),(R Z6302 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3528,(R (R Z7449 u16 16) u30 30),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z581 68),(R Z4779 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1599,(R Z5293 u112 112),Z1599,Z1599⟩,⟨Z2634,(R (R Z6706 u64 64) u111 111),Z2634,Z2634⟩,⟨Z3758,(R Z7650 u30 30),Z3758,Z3758⟩⟩,⟨⟨Z914,(R Z4896 u78 78),Z914,Z914⟩,⟨(R u68 Z1857 68),(R Z5480 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R (R Z6992 u30 30) u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4005 u78 78),(R (R Z7791 u31 31) u111 111),(R Z4005 u78 78),(R Z4005 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4306,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,Z5046,Z1128,Z1128⟩,⟨Z2147,(R Z5736 u112 112),Z2147,Z2147⟩,⟨(R (R Z3259 u123 123) u125 125),(R (R Z7256 u30 30) u64 64),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z384,(R Z4656 u112 112),Z384,Z384⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨Z2365,Z6370,Z2365,Z2365⟩,⟨Z3585,(R (R Z7471 u16 16) u111 111),Z3585,Z3585⟩⟩,⟨⟨(R (R (R Z675 u13 13) u16 16) u30 30),(R (R Z4803 u78 78) u91 91),(R (R (R Z675 u13 13) u16 16) u30 30),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R Z5352 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R (R Z6790 u16 16) u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3806,Z7676,Z3806,Z3806⟩⟩,⟨⟨(R Z969 u91 91),(R Z4922 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R Z5527 u102 102),Z1931,Z1931⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7031 u111 111),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨(R Z4042 u78 78),(R (R Z7831 u64 64) u111 111),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4366 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R Z5073 u91 91),Z1172,Z1172⟩,⟨(R Z2185 u122 122),(R Z5801 u112 112),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3359,(R (R Z7402 u16 16) u31 31),Z3359,Z3359⟩⟩,⟨⟨Z459,(R Z4737 u78 78),Z459,Z459⟩,⟨Z1396,(R (R Z5215 u91 91) u112 112),Z1396,Z1396⟩,⟨Z2455,(R Z6494 u30 30),Z2455,Z2455⟩,⟨Z3633,(R Z7503 u31 31),Z3633,Z3633⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4838 u78 78) u102 102),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R Z1764 u102 102),Z5407,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2737 117),(R (R Z6853 u31 31) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3861,Z7719,Z3861,Z3861⟩⟩,⟨⟨(R u68 Z1010 68),Z4947,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z5553,Z1984,Z1984⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z7079 u16 16) u111 111),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,Z4119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33929 ok33929)
