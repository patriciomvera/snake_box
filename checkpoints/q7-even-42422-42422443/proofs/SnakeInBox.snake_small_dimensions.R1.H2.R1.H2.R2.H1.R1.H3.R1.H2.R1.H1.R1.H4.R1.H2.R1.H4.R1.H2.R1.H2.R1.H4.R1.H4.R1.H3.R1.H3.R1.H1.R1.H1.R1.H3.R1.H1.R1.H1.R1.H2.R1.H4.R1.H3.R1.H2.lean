import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27503 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113258758340686) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 9298086866831360507980) (lf 11342766245) (lf 11342766245)) (node (lf 8781587041621250719886) (lf 140751447810128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 14020088513050675347516) (lf 990888685782564896) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7379454317793767374980) (lf 1135009369000722460) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458745999) (lf 1135032458745249882) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526426882073) (lf 8560136003903971360780) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178789) (lf 990896383437815856) (lf 3178789) (lf 3178789))) (node (node (lf 1543675923) (lf 102265185501242) (lf 1543675923) (lf 1543675923)) (node (lf 8389107771) (lf 140754333843470) (lf 8389107771) (lf 8389107771)) (node (lf 62129454243941) (lf 7010456383720266088468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244383) (lf 140750642462788) (lf 3244383) (lf 3244383))) (node (node (lf 15944730714125) (lf 963865985822670894) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 124809335046180) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 8560081966206000955414) (lf 8523735087) (lf 8523735087)) (lf 9060433948))) (node (node (node (lf 1204359) (lf 9060679770) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 1135019264605732940) (lf 3959775243) (lf 3959775243)) (node (lf 14027432081) (lf 6936615359831718608908) (lf 14027432081) (lf 14027432081)) (node (lf 140204310388927) (lf 990899680899006496) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1155085) (lf 113257751363612) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135032458745348196) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 990873291411587086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3424567) (lf 120958897029180) (lf 3424567) (lf 3424567))) (node (node (lf 1243006692703223812) (lf 113260301844558) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823216705583) (lf 1022405086409916438) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108407095464) (lf 1153011674492731412) (lf 128108407095464) (lf 128108407095464)) (node (lf 3457387) (lf 140751447769168) (lf 3457387) (lf 3457387))) (node (node (lf 105014032031895) (lf 95665565597742) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012101) (lf 1022425978875985968) (lf 15638012101) (lf 15638012101)) (node (lf 811091) (lf 828750302701420570) (lf 811091) (lf 811091)) (lf 117658348462166))) (node (node (node (lf 1613957) (lf 139646903238776) (lf 1613957) (lf 1613957)) (node (lf 12684976269) (lf 113257214591054) (lf 12684976269) (lf 12684976269)) (node (lf 14832836805) (lf 6936651388628737638412) (lf 14832836805) (lf 14832836805)) (node (lf 3211529) (lf 990883188492779556) (lf 3211529) (lf 3211529))) (node (node (lf 96217938911371) (lf 125351171489820) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684927125) (lf 1022398488668962828) (lf 12684927125) (lf 12684927125)) (node (lf 14832771233) (lf 8560081961807954444302) (lf 14832771233) (lf 14832771233)) (node (lf 3293509) (lf 140753059119208) (lf 3293509) (lf 3293509))) (node (node (lf 2214797333) (lf 125354929750116) (lf 2214797333) (lf 2214797333)) (node (lf 1441185969645944864) (lf 1022420479841370138) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1941707) (lf 990895282047123476) (lf 1941707) (lf 1941707)) (lf 3473785)) (node (node (lf 2885984291) (lf 927843784665448506) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 17181728952) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121131109) (lf 140749837647898) (lf 8121131109) (lf 8121131109)) (lf 927837189810274350))) (node (node (node (lf 598057) (lf 963865983540641820) (lf 598057) (lf 598057)) (node (lf 1062952877964951692) (lf 117655261102166) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 103367511432038939215151174) (lf 8560009903114404757516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 1153024869840420902) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 918829992099020846) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1044959917515800588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859779) (lf 1153035863346249742) (lf 1859779) (lf 1859779)) (node (lf 3260753) (lf 990906279982137406) (lf 3260753) (lf 3260753))) (node (node (lf 32437539397643) (lf 837765195048108078) (lf 32437539397643) (lf 32437539397643)) (node (lf 8412634141899923931268) (lf 1022421579755667488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501005) (lf 1044916484390502420) (lf 8389501005) (lf 8389501005)) (lf 3539327)) (node (node (lf 6912548903) (lf 1026922976467779642) (lf 6912548903) (lf 6912548903)) (node (lf 1695823) (lf 1022431477776384068) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 1044956070164627482) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 112159112249420)))) (node (node (node (node (lf 548871) (lf 1026938371845161046) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 963882478497087564) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 124809066037336) (lf 1712209) (lf 1712209)) (node (lf 1153060609606779068) (lf 120958628397088) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1812062219) (lf 112156226453532) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 138546787434586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1549304248486395928) (lf 1153025967607234572) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3309861) (lf 8560172052492199690288) (lf 3309861) (lf 3309861))) (node (node (lf 10134659219) (lf 927853684028194892) (lf 10134659219) (lf 10134659219)) (node (lf 16980091067) (lf 124806918995988) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243913) (lf 1153006176934510612) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375461) (lf 936857580453101638) (lf 3375461) (lf 3375461))) (node (node (lf 33537319477269) (lf 95665028546606) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416069) (lf 1022413883576811558) (lf 5436416069) (lf 5436416069)) (node (lf 16040714415) (lf 1044936278686892054) (lf 16040714415) (lf 16040714415)) (lf 9060532252))) (node (node (node (lf 1335443) (lf 138547525812314) (lf 1335443) (lf 1335443)) (node (lf 1532075) (lf 1144026463994773580) (lf 1532075) (lf 1532075)) (node (lf 6107586627) (lf 5682263784414951669772) (lf 6107586627) (lf 6107586627)) (node (lf 1148555360443678910) (lf 990900780410650656) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 9887797112474236461060) (lf 1026938369496236060) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466531) (lf 9372081021903331885156) (lf 1466531) (lf 1466531)) (node (lf 16980353229) (lf 990876589946519566) (lf 16980353229) (lf 16980353229)) (node (lf 3391803) (lf 140750240546878) (lf 3391803) (lf 3391803))) (node (node (lf 1237015) (lf 1026938373388664918) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 1022424877619511318) (lf 140200551866527) (lf 140200551866527)) (node (lf 909421) (lf 7305703368091958116372) (lf 909421) (lf 909421)) (node (lf 3408241) (lf 17181671518) (lf 3408241) (lf 3408241))) (node (node (lf 855771900802187414) (lf 9372080992216517935150) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1663051) (lf 124806381682736) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 990879889286758426) (lf 2056439) (lf 2056439)) (lf 125354929872996))) (node (node (node (lf 319495) (lf 113260301500444) (lf 319495) (lf 319495)) (node (lf 12685025421) (lf 1026933972255146062) (lf 12685025421) (lf 12685025421)) (node (lf 120960776290500) (lf 6936669403027247153164) (lf 120960776290500) (lf 120960776290500)) (node (lf 3326217) (lf 1153035864822644772) (lf 3326217) (lf 3326217))) (node (node (lf 6420178585566483398790) (lf 1144039658134208540) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103366039732372) (lf 1022407284762116108) (lf 103366039732372) (lf 103366039732372)) (node (lf 17248755873) (lf 101164599984142) (lf 17248755873) (lf 17248755873)) (node (lf 3227975) (lf 990900782289698876) (lf 3227975) (lf 3227975))) (node (node (lf 10805780631) (lf 138549069316198) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 1022431474957811738) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 8560145015501272629268) (lf 1958091) (lf 1958091)) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 9371873833230728282170) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 138003474776124) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 8560136011600552755226) (lf 8121147495) (lf 8121147495)) (lf 1135002771930857477))) (node (node (node (lf 1384583) (lf 95665028186140) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 1026938369630568534) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415303) (lf 828759097855049740) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 7674737338654227218470) (lf 3211543) (lf 3211543))) (node (node (lf 9731956877) (lf 1026916383156109358) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124557991190806554) (lf 1022401787338113038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 140752253468686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490135) (lf 1044956072580546622) (lf 3490135) (lf 3490135))) (node (node (lf 50031738707979) (lf 9371783754641110941742) (lf 50031738707979) (lf 50031738707979)) (node (lf 56630687948871) (lf 1022435873407041568) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484301) (lf 990876590483390486) (lf 16980484301) (lf 16980484301)) (lf 9060532229)) (node (node (lf 783718705347707014) (lf 9371972912422530613306) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232104501263) (lf 1044959921273897028) (lf 52232104501263) (lf 52232104501263)) (node (lf 1024123) (lf 6125057710773940551712) (lf 1024123) (lf 1024123)) (lf 112159112495180)))) (node (node (node (node (lf 286739) (lf 117656804851798) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 112158239834188) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418185) (lf 127558584336488) (lf 62127843418185) (lf 62127843418185)) (node (lf 14093884496544902529118) (lf 7674692299359418548256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476770955) (lf 112158239719452) (lf 11476770955) (lf 11476770955)) (node (lf 3288719401) (lf 139646433362010) (lf 3288719401) (lf 3288719401)) (node (lf 14564384921) (lf 1153035863212032012) (lf 14564384921) (lf 14564384921)) (node (lf 3309867) (lf 990906279042613296) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 112160790151244) (lf 10403111059) (lf 10403111059)) (node (lf 516155) (lf 1022431474555158548) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 7010483405318030360596) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359079) (lf 140752253927494) (lf 3359079) (lf 3359079))) (node (node (lf 10478020865789331144716) (lf 1026916379398012974) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047094345) (lf 1022431475763118118) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510992432) (lf 1153024868766679062) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 138547525812252))) (node (node (node (lf 1089541) (lf 125353252028516) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 963883575995449422) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 6936642381429482881036) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 8560226086891635212320) (lf 3195139) (lf 3195139))) (node (node (lf 918813498284261508) (lf 1135024762163740700) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685090995) (lf 138546787582054) (lf 12685090995) (lf 12685090995)) (node (lf 69825364418639) (lf 7674566188674247294990) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 120959568117830) (lf 3522875) (lf 3522875))) (node (node (lf 118208171532435) (lf 1135024764445753430) (lf 118208171532435) (lf 118208171532435)) (node (lf 139650796044446) (lf 124809334931478) (lf 139650796044446) (lf 139650796044446)) (node (lf 909387) (lf 8560081965106489327636) (lf 909387) (lf 909387)) (lf 3539313)) (node (node (lf 1318945) (lf 918836585410691130) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 124807187726396) (lf 13893214411) (lf 13893214411)) (node (lf 2056419) (lf 1153011674895384602) (lf 2056419) (lf 2056419)) (lf 10604290168))) (node (node (node (lf 1368199) (lf 10604036124) (lf 1368199) (lf 1368199)) (node (lf 15906349221) (lf 1135020364117360718) (lf 15906349221) (lf 15906349221)) (node (lf 120960776175764) (lf 8559982881516640485388) (lf 120960776175764) (lf 120960776175764)) (node (lf 3326221) (lf 828759099599880230) (lf 3326221) (lf 3326221))) (node (node (lf 7600842271574514024582) (lf 139646433280028) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1396180759832051750) (lf 1022420478901846028) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 140752254075040) (lf 1153024868229808142) (lf 140752254075040) (lf 140752254075040)) (node (lf 3375437) (lf 1153035866433257532) (lf 3375437) (lf 3375437))) (node (node (lf 12416393365) (lf 139648580960368) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 124804905287706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056395) (lf 990906277163565076) (lf 2056395) (lf 2056395)) (lf 3506557)) (node (node (lf 11342749859) (lf 963872582892437562) (lf 11342749859) (lf 11342749859)) (node (lf 130306155323533) (lf 140754334220348) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800663) (lf 990899680496353306) (lf 8523800663) (lf 8523800663)) (lf 102261426962439))) (node (node (node (lf 1384581) (lf 918836583665713180) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 1135024762163953750) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116066455) (lf 882806691430170636) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162395) (lf 140752253665318) (lf 3162395) (lf 3162395))) (node (node (lf 10805715085) (lf 1135002774213197870) (lf 10805715085) (lf 10805715085)) (node (lf 103916399583387) (lf 124806918946830) (lf 103916399583387) (lf 103916399583387)) (node (lf 1062977070778040484) (lf 6124994653782087483412) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277145) (lf 7674737355146901635140) (lf 3277145) (lf 3277145))) (node (node (lf 837756402512576650) (lf 7896134300734210031662) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 98531217821735768226848774) (lf 1044959918857977888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211047) (lf 7305631311597431685142) (lf 7584211047) (lf 7584211047)) (lf 10603429895)) (node (node (lf 95668720124038) (lf 1144016568390041658) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912858300559) (lf 124809335324742) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072827) (lf 8560027928508030550048) (lf 2072827) (lf 2072827)) (lf 963883575726948357)))) (node (node (node (node (lf 1204357) (lf 125353251864666) (lf 1204357) (lf 1204357)) (node (lf 3154468899) (lf 1026932873280389196) (lf 3154468899) (lf 3154468899)) (node (lf 12396716465226405969936) (lf 17181728862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 115457101795695841518534718) (lf 990896382364074016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13624270987) (lf 113255738097692) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 125352379465828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696389844703002698) (lf 1044956069225103372) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244337) (lf 1153040263674527792) (lf 3244337) (lf 3244337))) (node (node (lf 14161240211) (lf 963883580558852174) (lf 14161240211) (lf 14161240211)) (node (lf 1040447) (lf 124804502634516) (lf 1040447) (lf 1040447)) (node (lf 66528037642313) (lf 1153009475469443092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506535) (lf 1153040265822011472) (lf 3506535) (lf 3506535))) (node (node (lf 88521357582479) (lf 9371972905825460846638) (lf 88521357582479) (lf 88521357582479)) (node (lf 14564270279) (lf 1044959919260631078) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 1044956069896192022) (lf 958547) (lf 958547)) (lf 112160790323276))) (node (node (node (lf 565253) (lf 8926396518) (lf 565253) (lf 565253)) (node (lf 12685025451) (lf 963883578008715342) (lf 12685025451) (lf 12685025451)) (node (lf 14564352149) (lf 990873291277369356) (lf 14564352149) (lf 14564352149)) (node (lf 3514795) (lf 1044956070567280672) (lf 3514795) (lf 3514795))) (node (node (lf 9961593089371192508422) (lf 7516930076) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12013838485) (lf 139646433427568) (lf 12013838485) (lf 12013838485)) (node (lf 14832836817) (lf 990883187016384526) (lf 14832836817) (lf 14832836817)) (node (lf 3473729) (lf 120960776077400) (lf 3473729) (lf 3473729))) (node (node (lf 963857191877664902) (lf 10604183642) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228259873) (lf 1022405086678351898) (lf 4228259873) (lf 4228259873)) (node (lf 614443) (lf 101165002637332) (lf 614443) (lf 614443)) (lf 3375481)) (node (node (lf 10805829785) (lf 9371864826031473524794) (lf 10805829785) (lf 10805829785)) (node (lf 13893197963) (lf 124809066774616) (lf 13893197963) (lf 13893197963)) (node (lf 1859763) (lf 1153018271965249562) (lf 1859763) (lf 1859763)) (lf 138549069406332))) (node (node (node (lf 335889) (lf 139648580960284) (lf 335889) (lf 335889)) (node (lf 1062952877965000868) (lf 1144027563506466894) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232775720983) (lf 6936696424625011425292) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 120958628446246) (lf 3260687) (lf 3260687))) (node (node (lf 3288473615) (lf 138546787581980) (lf 3288473615) (lf 3288473615)) (node (lf 12416516248) (lf 1022431474018287628) (lf 12416516248) (lf 12416516248)) (node (lf 843875) (lf 7969885230639977381902) (lf 843875) (lf 843875)) (node (lf 3490127) (lf 140750105591868) (lf 3490127) (lf 3490127))) (node (node (lf 14564139161) (lf 7600896323561772761134) (lf 14564139161) (lf 14564139161)) (node (lf 13758931139) (lf 1022408385615937568) (lf 13758931139) (lf 13758931139)) (node (lf 8389533805) (lf 1153040261795479572) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 15369314469) (lf 102262098313274) (lf 15369314469) (lf 15369314469)) (node (lf 8117504253868195217548) (lf 138003474792510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974935) (lf 1153035864151556122) (lf 974935) (lf 974935)) (lf 102263642062906))) (node (node (node (lf 1646737) (lf 1026922976333217820) (lf 1646737) (lf 1646737)) (node (lf 131404458762415) (lf 9372081014206750490710) (lf 131404458762415) (lf 131404458762415)) (node (lf 9076770979996205891734) (lf 7010609501709550452748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211553) (lf 1044936280431722544) (lf 3211553) (lf 3211553))) (node (node (lf 14027071633) (lf 963872585442574394) (lf 14027071633) (lf 14027071633)) (node (lf 9224218816401005428890) (lf 1022435872199081998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 5903651739295679725588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 8560226106682844512324) (lf 3440987) (lf 3440987))) (node (node (lf 102264984453258) (lf 927837188266770478) (lf 102264984453258) (lf 102264984453258)) (node (lf 963880284776317062) (lf 1022421580024102948) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735143) (lf 7231871356900223533078) (lf 8523735143) (lf 8523735143)) (lf 102263641554972)) (node (node (lf 7046766631) (lf 1135009369001230394) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 1022435876628267088) (lf 113813078204559) (lf 113813078204559)) (node (lf 1711436586065756268) (lf 8560036935707285307424) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1026933971449659397))))) (node (node (node (node (node (lf 155653) (lf 1144027563976278094) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 963882476483821644) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416656526) (lf 140752723771472) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141304224522429) (lf 8560081971703559094304) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1138699) (lf 1144016568389681180) (lf 1138699) (lf 1138699)) (node (lf 7010555477762724118670) (lf 1144039658134208602) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1549304248486510664) (lf 1153024868095590412) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195173) (lf 1153025970023153712) (lf 3195173) (lf 3195173))) (node (node (lf 1812111379) (lf 102265185566778) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860061) (lf 1022401787740766228) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755045) (lf 7674539170375017906196) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 1153049061109858372) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025429) (lf 9298122879135705120814) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416071) (lf 124805576376356) (lf 5436416071) (lf 5436416071)) (node (lf 7449731119) (lf 1153018271696814102) (lf 7449731119) (lf 7449731119)) (lf 125351036682247))) (node (node (node (lf 1204363) (lf 138546787336197) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 1144026463994691660) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 941365585509941392) (lf 7674485122781442850828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153061709118619886) (lf 8560172043696106668064) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 9887580933094851559428) (lf 1135020364117164060) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 483379) (lf 1144039658134306916) (lf 483379) (lf 483379)) (node (lf 1810637) (lf 1153002877996924942) (lf 1810637) (lf 1810637)) (node (lf 3473719) (lf 140750106329148) (lf 3473719) (lf 3473719))) (node (node (lf 1243008891927830532) (lf 1135020366399242318) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 8523341871) (lf 1022407285433204758) (lf 8523341871) (lf 8523341871)) (node (lf 128108407095464) (lf 990883187419037716) (lf 128108407095464) (lf 128108407095464)) (node (lf 3539307) (lf 1153049061915164752) (lf 3539307) (lf 3539307))) (node (node (lf 105014032031887) (lf 1135002771931398190) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564335817) (lf 1022431476434206768) (lf 14564335817) (lf 14564335817)) (node (lf 811059) (lf 6936696432321592819738) (lf 811059) (lf 811059)) (lf 117658348478550))) (node (node (node (lf 1105927) (lf 95668115193884) (lf 1105927) (lf 1105927)) (node (lf 12685025445) (lf 113257751461966) (lf 12685025445) (lf 12685025445)) (node (lf 14832836757) (lf 990874390789013516) (lf 14832836757) (lf 14832836757)) (node (lf 3227913) (lf 120958628429860) (lf 3227913) (lf 3227913))) (node (node (lf 113810124955787) (lf 125351842578460) (lf 113810124955787) (lf 113810124955787)) (node (lf 103366442500260) (lf 1022399588180606988) (lf 103366442500260) (lf 103366442500260)) (node (lf 17248788641) (lf 1153018271159943182) (lf 17248788641) (lf 17248788641)) (node (lf 3342661) (lf 990896384243122236) (lf 3342661) (lf 3342661))) (node (node (lf 5972893717) (lf 1135032461027147876) (lf 5972893717) (lf 5972893717)) (node (lf 175925887369248) (lf 1022421579353014298) (lf 175925887369248) (lf 175925887369248)) (node (lf 1941675) (lf 8560136008302017871892) (lf 1941675) (lf 1941675)) (lf 3187075)) (node (node (lf 3422855203) (lf 927843785336537146) (lf 3422855203) (lf 3422855203)) (node (lf 12249124497688531386380) (lf 1022424880169648188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389566565) (lf 7010609509406131847194) (lf 8389566565) (lf 8389566565)) (lf 95666437832750))) (node (node (node (lf 79791760605869320014184452) (lf 95663551791132) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 117655797973078) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1153009474932572172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 990896382766727206) (lf 3227925) (lf 3227925))) (node (node (lf 3288604689) (lf 927837191353778222) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665754) (lf 140752723214348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859747) (lf 1153040261392826382) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 8560226103384309628990) (lf 3342673) (lf 3342673))) (node (node (lf 50029725442059) (lf 837765195719196718) (lf 50029725442059) (lf 50029725442059)) (node (lf 1630279) (lf 1022424878290599968) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 140747421237268) (lf 16980484325) (lf 16980484325)) (lf 102263507337223)) (node (node (lf 6912598055) (lf 1026922977138868282) (lf 6912598055) (lf 6912598055)) (node (lf 52232238784583) (lf 1022435875822960708) (lf 52232238784583) (lf 52232238784583)) (node (lf 1693419988264583256) (lf 140752253567002) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026932871938015237)))) (node (node (node (node (lf 155659) (lf 117656804704342) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 9298122895628379537484) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 1044959922616074328) (lf 62127843434573) (lf 62127843434573)) (node (lf 1139548160517701820) (lf 1044936279357980704) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2885902347) (lf 1026932871938015260) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 139646433280090) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777879) (lf 8560172032700990390284) (lf 1777879) (lf 1777879)) (node (lf 3162407) (lf 1153029268558086192) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 963882481047224396) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 1022420479438716948) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243881) (lf 6493974571253223391252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391845) (lf 8560226107782356140102) (lf 3391845) (lf 3391845))) (node (node (lf 33537319477261) (lf 95665565417518) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286981) (lf 124806919143462) (lf 5973286981) (lf 5973286981)) (node (lf 62129722695761) (lf 140749837615126) (lf 62129722695761) (lf 62129722695761)) (lf 7516422151))) (node (node (node (lf 1597587) (lf 125353251881060) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 1135019264605880396) (lf 1400971) (lf 1400971)) (node (lf 6107586579) (lf 5903624713299868942348) (lf 6107586579) (lf 6107586579)) (node (lf 17249067261) (lf 8560181050895361425440) (lf 17249067261) (lf 17249067261))) (node (node (lf 9731940491) (lf 117654589980700) (lf 9731940491) (lf 9731940491)) (node (lf 1466515) (lf 8053981286) (lf 1466515) (lf 1466515)) (node (lf 52232909938767) (lf 1153006176531857422) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 1044942878038360132) (lf 3440955) (lf 3440955))) (node (node (lf 10256777027746147745798) (lf 117658348208214) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200551768223) (lf 1022425977131155478) (lf 140200551768223) (lf 140200551768223)) (node (lf 893027) (lf 7674638249566820237332) (lf 893027) (lf 893027)) (node (lf 3441009) (lf 140753059414120) (lf 3441009) (lf 3441009))) (node (node (lf 855771900802187406) (lf 7600977394952135344186) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5302231115) (lf 1044959919931719728) (lf 5302231115) (lf 5302231115)) (node (lf 2023651) (lf 8560009910810986151962) (lf 2023651) (lf 2023651)) (lf 10604290150))) (node (node (node (lf 581639) (lf 117658348077084) (lf 581639) (lf 581639)) (node (lf 15906349233) (lf 1026933972792016974) (lf 15906349233) (lf 15906349233)) (node (lf 120960776290452) (lf 7010456379322219577356) (lf 120960776290452) (lf 120960776290452)) (node (lf 3195149) (lf 1153040262869221412) (lf 3195149) (lf 3195149))) (node (node (lf 7600770206283894702214) (lf 7517028380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103366442385556) (lf 1022408384273760268) (lf 103366442385556) (lf 103366442385556)) (node (lf 17248690337) (lf 1044936278150021134) (lf 17248690337) (lf 17248690337)) (node (lf 3260743) (lf 1153030368875036732) (lf 3260743) (lf 3260743))) (node (node (lf 12416393367) (lf 139648580960358) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 1022435873004388378) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 1153025968144105492) (lf 1958059) (lf 1958059)) (lf 3416479)) (node (node (lf 1351717) (lf 963872580879171642) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 124807186989116) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 1153024869035114522) (lf 8121147479) (lf 8121147479)) (lf 1135002772535476270))) (node (node (node (lf 1646727) (lf 95665565057052) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 9371972927815693402198) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 990906278371524646) (lf 3227927) (lf 3227927))) (node (node (lf 10805715087) (lf 95668115652654) (lf 10805715087) (lf 10805715087)) (node (lf 105016045559987) (lf 1022405085873045518) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280612) (lf 140747018584078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178841) (lf 140752253861950) (lf 3178841) (lf 3178841))) (node (node (lf 10404368996933625331722) (lf 7896125293534955274286) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98530627489893313900199942) (lf 124809335013408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072813) (lf 1153006177068728342) (lf 2072813) (lf 2072813)) (lf 9060614149)) (node (node (lf 783718705347707014) (lf 102262098411578) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929465414) (lf 140752723673156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1040507) (lf 6493992592248802672672) (lf 1040507) (lf 1040507)) (lf 1135019264605519877)))) (node (node (node (node (lf 548883) (lf 1144031961552699397) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 1144026463994593356) (lf 15637881001) (lf 15637881001)) (node (lf 12396576851988690042896) (lf 17181728988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529086) (lf 990895282852429856) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13624254603) (lf 1135019264605519900) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 138546787582042) (lf 3288719377) (lf 3288719377)) (node (lf 1777865) (lf 990910674673270796) (lf 1777865) (lf 1777865)) (node (lf 3359023) (lf 936845485825196080) (lf 3359023) (lf 3359023))) (node (node (lf 12013723795) (lf 112160790216780) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 1022435872601735188) (lf 4228341807) (lf 4228341807)) (node (lf 62129454227529) (lf 7674566191972782178324) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408231) (lf 140750776680518) (lf 3408231) (lf 3408231))) (node (node (lf 88521357615255) (lf 1026916380069101614) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047159881) (lf 1022435873809694758) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488510795824) (lf 1153025968278323222) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 139647037456412))) (node (node (node (lf 106501) (lf 1135032459349426276) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 8412679181188222074958) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 7010429357724455305228) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 1153035864554209312) (lf 3260675) (lf 3260675))) (node (node (lf 1171471) (lf 1144031961552699420) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 139646433427558) (lf 12416606357) (lf 12416606357)) (node (lf 1576312102422495310) (lf 1153009475066789902) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3350935) (lf 108863999950918) (lf 3350935) (lf 3350935))) (node (node (lf 711652314142883974) (lf 125354929586266) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019321196232862) (lf 124804636852246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909355) (lf 1153018271562596372) (lf 909355) (lf 909355)) (lf 3359091)) (node (node (lf 2214830105) (lf 918836586081779770) (lf 2214830105) (lf 2214830105)) (node (lf 13758980291) (lf 124807724597316) (lf 13758980291) (lf 13758980291)) (node (lf 2056403) (lf 990883187821690906) (lf 2056403) (lf 2056403)) (lf 10604306552))) (node (node (node (lf 1630343) (lf 10604118044) (lf 1630343) (lf 1630343)) (node (lf 15906152589) (lf 113257751642190) (lf 15906152589) (lf 15906152589)) (node (lf 1761367) (lf 1153006176397639692) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 990888686185218086) (lf 3162383) (lf 3162383))) (node (node (lf 1187857) (lf 8053981212) (lf 1187857) (lf 1187857)) (node (lf 1396180759832051734) (lf 1022421578413490188) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 140752254009504) (lf 990896381156114446) (lf 140752254009504) (lf 140752254009504)) (node (lf 3457357) (lf 1153040264479834172) (lf 3457357) (lf 3457357))) (node (node (lf 14563877013) (lf 138549069316216) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1044959918455324698) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 8560226080294565445652) (lf 1663147) (lf 1663147)) (lf 3539325)) (node (node (lf 1351843) (lf 9298122885732774887482) (lf 1351843) (lf 1351843)) (node (lf 121509793800333) (lf 1022424880303865918) (lf 121509793800333) (lf 121509793800333)) (node (lf 1040503) (lf 8560181047596826542106) (lf 1040503) (lf 1040503)) (lf 102262098051077))) (node (node (node (lf 1646725) (lf 927843783054671900) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 1144031961552912470) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108004270019068102) (lf 120958628233228) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277083) (lf 882806693846089776) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 1144009973467955246) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 1022424877082640398) (lf 105015911276699) (lf 105015911276699)) (node (lf 1044961022799544484) (lf 828744804740546580) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342681) (lf 8560181070686570725444) (lf 3342681) (lf 3342681))) (node (node (lf 86871821664394) (lf 927837186790375470) (lf 86871821664394) (lf 86871821664394)) (node (lf 118211393151171) (lf 140752723378208) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523751535) (lf 7674566193072293806102) (lf 8523751535) (lf 8523751535)) (lf 10604306460)) (node (node (lf 1384489) (lf 102262635364410) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 124807858077766) (lf 131405666967751) (lf 131405666967751)) (node (lf 2089211) (lf 6494001599448057430048) (lf 2089211) (lf 2089211)) (lf 963883578881130574)))) (node (node (node (node (lf 1335429) (lf 7516930053) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 9298185946023162839116) (lf 3959808043) (lf 3959808043)) (node (lf 14027448525) (lf 17181925470) (lf 14027448525) (lf 14027448525)) (node (lf 141304358953199) (lf 8560145022098342395936) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11476885643) (lf 1026933971449659420) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 1135032458745266276) (lf 11879702697) (lf 11879702697)) (node (lf 12765696389844703002650) (lf 140752253452300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260721) (lf 140752253747248) (lf 3260721) (lf 3260721))) (node (node (lf 7748434236364146507923) (lf 113260301598798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 1044959918052671508) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642281) (lf 828752501322055700) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539303) (lf 120960238469200) (lf 3539303) (lf 3539303))) (node (node (lf 105014166282391) (lf 95665028644910) (lf 105014166282391) (lf 105014166282391)) (node (lf 15638012103) (lf 140752723427366) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 140752253534230) (lf 958515) (lf 958515)) (lf 112160790339660))) (node (node (node (lf 1155205) (lf 138547391594598) (lf 1155205) (lf 1155205)) (node (lf 11879669901) (lf 9298122896727891165262) (lf 11879669901) (lf 11879669901)) (node (lf 14832787653) (lf 8559955859918876213260) (lf 14832787653) (lf 14832787653)) (node (lf 3547567) (lf 140752253616160) (lf 3547567) (lf 3547567))) (node (node (lf 9961593105863934074886) (lf 8053800988) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12685090981) (lf 1144052852273938544) (lf 12685090981) (lf 12685090981)) (node (lf 17248788697) (lf 1153012773601722382) (lf 17248788697) (lf 17248788697)) (node (lf 3522881) (lf 140751985377368) (lf 3522881) (lf 3522881))) (node (node (lf 1677910037) (lf 138549069316186) (lf 1677910037) (lf 1677910037)) (node (lf 4094042145) (lf 1022407285701640218) (lf 4094042145) (lf 4094042145)) (node (lf 109412288176133264657432618) (lf 1044936278552674324) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408249)) (node (node (lf 10805829777) (lf 7896134307331279798330) (lf 10805829777) (lf 10805829777)) (node (lf 927853687049044106) (lf 15235514552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 891813891624452122) (lf 1728691) (lf 1728691)) (lf 139648581017726))) (node (node (node (lf 598033) (lf 837765192095219740) (lf 598033) (lf 598033)) (node (lf 1062946280492531852) (lf 9372081009808703979598) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 65426915254343) (lf 7010483400919983849484) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293455) (lf 1044936279760633894) (lf 3293455) (lf 3293455))) (node (node (lf 5435957263) (lf 139646433427484) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 1022435872064864268) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 990900779202691086) (lf 811075) (lf 811075)) (node (lf 3178833) (lf 1153049060572987452) (lf 3178833) (lf 3178833))) (node (node (lf 1269787) (lf 7896044228741662457902) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 1022413883174158368) (lf 15369543875) (lf 15369543875)) (node (lf 7584194637) (lf 120956211937300) (lf 7584194637) (lf 7584194637)) (lf 3441023)) (node (node (lf 1876133) (lf 102262635184186) (lf 1876133) (lf 1876133)) (node (lf 8707854109071898132620) (lf 140752723623998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783959) (lf 990910675612794906) (lf 17114783959) (lf 17114783959)) (lf 1144016568860000314))) (node (node (node (lf 1384601) (lf 102261426962460) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 125351171489882) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108004270018969750) (lf 7305757406889440149516) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244321) (lf 140749837828144) (lf 3244321) (lf 3244321))) (node (node (lf 14027202705) (lf 102265185321018) (lf 14027202705) (lf 14027202705)) (node (lf 9224227823600260169882) (lf 124809334865934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 6493947549655459119124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755))) (node (node (lf 18143888236565) (lf 9298086850338686091310) (lf 18143888236565) (lf 18143888236565)) (node (lf 963883583378350214) (lf 1022424878559035428) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7449927759) (lf 7305658333195195957270) (lf 7449927759) (lf 7449927759)) (lf 113258757996572)) (node (node (lf 3288670245) (lf 1144016568390189114) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 124809335406672) (lf 131405532684431) (lf 131405532684431)) (node (lf 14020088513050675347516) (lf 828759099197227040) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1026933973664432206))))) (node (node (node (node (node (lf 548869) (lf 117656670388310) (lf 548869) (lf 548869)) (node (lf 12416524455) (lf 8412679180088710447180) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416623758) (lf 140754334384208) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153060609606910172) (lf 1153018272367902752) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1006739467) (lf 927853678659469340) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 7517028442) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549287205854838808) (lf 990896381021896716) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227941) (lf 7674728336952530599984) (lf 3227941) (lf 3227941))) (node (node (lf 1812127763) (lf 1135009371282964538) (lf 1812127763) (lf 1812127763)) (node (lf 8389107741) (lf 1022405086275698708) (lf 8389107741) (lf 8389107741)) (node (lf 57731273498665) (lf 990876590349172756) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342687) (lf 7969930297422576746566) (lf 3342687) (lf 3342687))) (node (node (lf 33537051025421) (lf 9371909855430677545006) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973286983) (lf 1044959919126413348) (lf 5973286983) (lf 5973286983)) (node (lf 17114718415) (lf 936849887629803542) (lf 17114718415) (lf 17114718415)) (lf 125353386082332))) (node (node (node (lf 1335435) (lf 138547391594586) (lf 1335435) (lf 1335435)) (node (lf 1433771) (lf 112158240014412) (lf 1433771) (lf 1433771)) (node (lf 1728595) (lf 990869992742436876) (lf 1728595) (lf 1728595)) (node (lf 1153061709118619838) (lf 1153029267484344352) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 81000833945388945089052676) (lf 1144027563506122780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417827) (lf 1135032458745413732) (lf 417827) (lf 417827)) (node (lf 2072797) (lf 7305586271203111387150) (lf 2072797) (lf 2072797)) (node (lf 3522871) (lf 120959031246910) (lf 3522871) (lf 3522871))) (node (node (lf 1220755) (lf 1144027565653999694) (lf 1220755) (lf 1220755)) (node (lf 105015911243935) (lf 1022408384944848918) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638003880) (lf 1153012774004375572) (lf 15638003880) (lf 15638003880)) (node (lf 3285391) (lf 140752254074968) (lf 3285391) (lf 3285391))) (node (node (lf 105014031999119) (lf 1135002771931463726) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638077641) (lf 124809335144496) (lf 15638077641) (lf 15638077641)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987)) (lf 10604290138))) (node (node (node (lf 122887) (lf 102265185058844) (lf 122887) (lf 122887)) (node (lf 11879620749) (lf 1135020364117262414) (lf 11879620749) (lf 11879620749)) (node (lf 14564237461) (lf 5903651734897633214476) (lf 14564237461) (lf 14564237461)) (node (lf 3260681) (lf 1153024869706203172) (lf 3260681) (lf 3260681))) (node (node (lf 113811198697611) (lf 125352379449372) (lf 113811198697611) (lf 113811198697611)) (node (lf 103366442500244) (lf 1022401787203895308) (lf 103366442500244) (lf 103366442500244)) (node (lf 17248755921) (lf 891813890819145742) (lf 17248755921) (lf 17248755921)) (node (lf 3162439) (lf 990899682778054716) (lf 3162439) (lf 3162439))) (node (node (lf 5972959257) (lf 10604118118) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1022424877887946778) (lf 1597507) (lf 1597507)) (node (lf 1958115) (lf 1153024868632461332) (lf 1958115) (lf 1958115)) (lf 3219847)) (node (node (lf 11208532131) (lf 927843785873408058) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 1022431477239513148) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 7674692296060883664922) (lf 2023543) (lf 2023543)) (lf 1026916381478387758))) (node (node (node (lf 1187975) (lf 1026916379263352860) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 1135024762163773526) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038389123694614) (lf 7231862344203410636812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3277077) (lf 1153025969352065062) (lf 3277077) (lf 3277077))) (node (node (lf 5436088337) (lf 963865988372807726) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550600218) (lf 1022398488803180558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 120955809284110) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 1153035866567475262) (lf 3359063) (lf 3359063))) (node (node (lf 50031738724379) (lf 837765196256067630) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 1022425977802244128) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 1153049057888632852) (lf 15906676941) (lf 15906676941)) (lf 113258757996549)) (node (node (lf 88859811084653856798556166) (lf 1026922977675739194) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523106831) (lf 124809335308356) (lf 44535523106831) (lf 44535523106831)) (node (lf 1693419988264484952) (lf 140747823890458) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1026932874152804428)))) (node (node (node (node (lf 286731) (lf 117656804786262) (lf 286731) (lf 286731)) (node (lf 15637749925) (lf 9371909871923351961676) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434569) (lf 140752723837016) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089087) (lf 140749837697056) (lf 2089087) (lf 2089087))) (node (node (lf 9597722763) (lf 112157031759900) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8053981274) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 990906276626694156) (lf 14564384969) (lf 14564384969)) (node (lf 3211559) (lf 7674737344151785357360) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 112160789971020) (lf 12013707411) (lf 12013707411)) (node (lf 2072765) (lf 1022424877485293588) (lf 2072765) (lf 2072765)) (node (lf 66527500755017) (lf 828750302298767380) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 1153035867104346182) (lf 3424613) (lf 3424613))) (node (node (lf 33537050976269) (lf 1135002771931217966) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028805) (lf 1022424878693253158) (lf 7047028805) (lf 7047028805)) (node (lf 62129454063665) (lf 990895282181341206) (lf 62129454063665) (lf 62129454063665)) (lf 9060614172))) (node (node (node (lf 1597603) (lf 125353386098788) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 1144026463994839116) (lf 11745452195) (lf 11745452195)) (node (lf 1761491) (lf 6051198665889813790732) (lf 1761491) (lf 1761491)) (node (lf 17249059068) (lf 990906277968871456) (lf 17249059068) (lf 17249059068))) (node (node (lf 13758472331) (lf 117655261069340) (lf 13758472331) (lf 13758472331)) (node (lf 12550824099) (lf 138546787516518) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 6125039686479826386958) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 140750643200068) (lf 3473723) (lf 3473723))) (node (node (lf 118207768879251) (lf 117658348290134) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015844126878) (lf 1022431474689376278) (lf 105015844126878) (lf 105015844126878)) (node (lf 893003) (lf 990888684977258516) (lf 893003) (lf 893003)) (node (lf 3457393) (lf 140753058463838) (lf 3457393) (lf 3457393))) (node (node (lf 855771900802154638) (lf 918836584605384762) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6107537483) (lf 140752723509296) (lf 6107537483) (lf 6107537483)) (node (lf 2023635) (lf 1153009475872096282) (lf 2023635) (lf 2023635)) (lf 10604306534))) (node (node (node (lf 1171591) (lf 10603937820) (lf 1171591) (lf 1171591)) (node (lf 15906250893) (lf 9298185947122674466894) (lf 15906250893) (lf 15906250893)) (node (lf 118761350267028) (lf 7674539165976971395084) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244301) (lf 140752253648932) (lf 3244301) (lf 3244301))) (node (node (lf 7600842263877932630150) (lf 8053899292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228276247) (lf 1022413881831981068) (lf 4228276247) (lf 4228276247)) (node (lf 140752254075088) (lf 140749837549582) (lf 140752254075088) (lf 140752254075088)) (node (lf 3293511) (lf 990906279847919676) (lf 3293511) (lf 3293511))) (node (node (lf 14563877015) (lf 10604183664) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 124809334964250) (lf 13624729795) (lf 13624729795)) (node (lf 1859787) (lf 8560181044298291658772) (lf 1859787) (lf 1859787)) (lf 3441021)) (node (node (lf 1315073083908046852) (lf 963872581684478010) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912724033677) (lf 1044959920737026108) (lf 114912724033677) (lf 114912724033677)) (node (lf 991351) (lf 990896381961420826) (lf 991351) (lf 991351)) (lf 1026922978548154426))) (node (node (node (lf 1187973) (lf 1135002771930857500) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1135024762163871830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415255) (lf 990888684440387596) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 1153040263003439142) (lf 3277079) (lf 3277079))) (node (node (lf 11879456911) (lf 95668115734574) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559963) (lf 1022408384407977998) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 1153049057485979662) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211609) (lf 140750239809598) (lf 3211609) (lf 3211609))) (node (node (lf 102815008776339) (lf 918829987535618094) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217785703672605851654) (lf 138003474546720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941709) (lf 6493974572352735019030) (lf 1941709) (lf 1941709)) (lf 10603429893)) (node (node (lf 92370185240710) (lf 102262635282490) (lf 92370185240710) (lf 92370185240710)) (node (lf 100949364644899552838074382) (lf 1022431477910601798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007707) (lf 7674584212968361459744) (lf 1007707) (lf 1007707)) (lf 1135019265209892940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144031962022789206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 1026932872072429644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553901283135817486237712) (lf 17181925596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 14093884496544902398014) (lf 8560136014899087638560) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403045515) (lf 1144026463994478620) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 139646433427546) (lf 7583703087) (lf 7583703087)) (node (lf 1777817) (lf 1153040261258608652) (lf 1777817) (lf 1777817)) (node (lf 3457327) (lf 8560226095687728234544) (lf 3457327) (lf 3457327))) (node (node (lf 14161207443) (lf 1135019266887614540) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 124809334915092) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227497) (lf 990879888884105236) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424615) (lf 1153049061244076102) (lf 3424615) (lf 3424615))) (node (node (lf 88521357615247) (lf 1026916380605972526) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512069) (lf 124809335062566) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 7674737329858134196246) (lf 974965) (lf 974965)) (lf 95668115193861))) (node (node (node (lf 172037) (lf 1144039658604183652) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 963883576800755790) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 8560262115688654241824) (lf 3326211) (lf 3326211))) (node (node (lf 43433863553039) (lf 125351037190172) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685041829) (lf 1144052852273938534) (lf 12685041829) (lf 12685041829)) (node (lf 1576329145188302926) (lf 1153011674090078222) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3375425) (lf 114361558089808) (lf 3375425) (lf 3375425))) (node (node (lf 7895918115861830975622) (lf 10604036186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228358193) (lf 1044959918186889238) (lf 4228358193) (lf 4228358193)) (node (lf 811083) (lf 891813891221798932) (lf 811083) (lf 811083)) (lf 3424627)) (node (node (lf 2214830097) (lf 918836586618650682) (lf 2214830097) (lf 2214830097)) (node (lf 13758980235) (lf 124807858815046) (lf 13758980235) (lf 13758980235)) (node (lf 2056371) (lf 990888685379911706) (lf 2056371) (lf 2056371)) (lf 138549069316101))) (node (node (node (lf 139271) (lf 10604183580) (lf 139271) (lf 139271)) (node (lf 15906349197) (lf 1135020364117442638) (lf 15906349197) (lf 15906349197)) (node (lf 48934106587159) (lf 6493974566855176880140) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 8560081975002093977638) (lf 3211535) (lf 3211535))) (node (node (lf 1140973581) (lf 138546787516444) (lf 1140973581) (lf 1140973581)) (node (lf 1396180759831953430) (lf 1022424876948422668) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 140751985574048) (lf 1153025967741452302) (lf 140751985574048) (lf 140751985574048)) (node (lf 3440975) (lf 1044956072446328892) (lf 3440975) (lf 3440975))) (node (node (lf 12416458905) (lf 139648580960376) (lf 12416458905) (lf 12416458905)) (node (lf 11953832472922519257092) (lf 140752723329050) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9224444023323630321834) (lf 1153035863748902932) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359103)) (node (node (lf 1384613) (lf 9371909862027747311674) (lf 1384613) (lf 1384613)) (node (lf 130305886822541) (lf 1022431477373730878) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798679) (lf 990906277566218266) (lf 7986798679) (lf 7986798679)) (lf 102262098051079))) (node (node (node (lf 1253521) (lf 963872580610506780) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 1135024762164019286) (lf 97318524477583) (lf 97318524477583)) (node (lf 972895731106496662) (lf 1044936278015803404) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3490077) (lf 936849889374634032) (lf 3490077) (lf 3490077))) (node (node (lf 14026940557) (lf 918836589168787514) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 1022425976594284558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1062975421309026468) (lf 990874391325884436) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359067) (lf 1153030369411907652) (lf 3359067) (lf 3359067))) (node (node (lf 102265185853586) (lf 8412643134799017001006) (lf 102265185853586) (lf 102265185853586)) (node (lf 7896134315035445444742) (lf 1022408385884373028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 990879889018322966) (lf 7584211023) (lf 7584211023)) (lf 95666437472284)) (node (node (lf 2751782949) (lf 1135009369001164858) (lf 2751782949) (lf 2751782949)) (node (lf 114912858267791) (lf 1044959921408114758) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056379) (lf 828753601639006240) (lf 2056379) (lf 2056379)) (lf 963883579015348302)))) (node (node (node (node (lf 1597573) (lf 8926396506) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 112157703061580) (lf 3154468875) (lf 3154468875)) (node (lf 14027448521) (lf 140753059471464) (lf 14027448521) (lf 14027448521)) (node (lf 141304358953151) (lf 1153025968949411872) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 13624369291) (lf 113256543404060) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 1144039658134224996) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844702937114) (lf 140746884366348) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309873) (lf 140749300285488) (lf 3309873) (lf 3309873))) (node (node (lf 1220629) (lf 113260301697102) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 140752723279892) (lf 4228341807) (lf 4228341807)) (node (lf 15638233288) (lf 7231862348601457147924) (lf 15638233288) (lf 15638233288)) (node (lf 3359083) (lf 1044956073788506192) (lf 3359083) (lf 3359083))) (node (node (lf 105014166282383) (lf 95665565515822) (lf 105014166282383) (lf 105014166282383)) (node (lf 14027399365) (lf 124806919225392) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 140747555454998) (lf 974931) (lf 974931)) (lf 113260301951054))) (node (node (node (lf 1220741) (lf 138547391594608) (lf 1220741) (lf 1220741)) (node (lf 12684976293) (lf 9371909873022863589454) (lf 12684976293) (lf 12684976293)) (node (lf 14832787605) (lf 1153002877862707212) (lf 14832787605) (lf 14832787605)) (node (lf 3383707) (lf 140748226543648) (lf 3383707) (lf 3383707))) (node (node (lf 9961593105863866925062) (lf 138546787336220) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685090965) (lf 1144052852273938552) (lf 12685090965) (lf 12685090965)) (node (lf 14832836769) (lf 7674638246268285353998) (lf 14832836769) (lf 14832836769)) (node (lf 3547567) (lf 127558114279528) (lf 3547567) (lf 3547567))) (node (node (lf 2214797335) (lf 125354929602660) (lf 2214797335) (lf 2214797335)) (node (lf 175926021685296) (lf 1022408385213284378) (lf 175926021685296) (lf 175926021685296)) (node (lf 1958125) (lf 7010609506107596963860) (lf 1958125) (lf 1958125)) (lf 3424633)) (node (node (lf 88521290481808) (lf 927843783860142138) (lf 88521290481808) (lf 88521290481808)) (node (lf 1679437) (lf 16846127288) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 120958628347930) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 139648581034110))) (node (node (node (lf 335897) (lf 918829986595848220) (lf 335897) (lf 335897)) (node (lf 1062952877965000844) (lf 1026938369496268886) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 48934106488855) (lf 7674566187574735667212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 140749837746214) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 1144052852273938460) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399003) (lf 124809334849548) (lf 34638710399003) (lf 34638710399003)) (node (lf 811043) (lf 1153030365788028942) (lf 811043) (lf 811043)) (node (lf 3211601) (lf 891817186132803646) (lf 3211601) (lf 3211601))) (node (node (lf 32437539397651) (lf 837765194242801710) (lf 32437539397651) (lf 32437539397651)) (node (lf 13758963909) (lf 124806919094304) (lf 13758963909) (lf 13758963909)) (node (lf 8389501029) (lf 1044956069761974292) (lf 8389501029) (lf 8389501029)) (lf 3473791)) (node (node (lf 1368103) (lf 1135009369000984634) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 140754334236734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528306077785) (lf 1153040262198132762) (lf 66528306077785) (lf 66528306077785)) (lf 963882479369502796))) (node (node (node (lf 1646745) (lf 102262098051100) (lf 1646745) (lf 1646745)) (node (lf 105015105904783) (lf 125351842578522) (lf 105015105904783) (lf 105015105904783)) (node (lf 1108003719927611542) (lf 990895281510252556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277089) (lf 990895283926171696) (lf 3277089) (lf 3277089))) (node (node (lf 7674638256168252850316) (lf 1026922980225876026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 1044959917650018318) (lf 1548349) (lf 1548349)) (node (lf 108203214782563297027211302) (lf 828747003763834900) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490139) (lf 1153040265016705092) (lf 3490139) (lf 3490139))) (node (node (lf 18143888236557) (lf 963865983809404974) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583311200390) (lf 1022425978070679588) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927727) (lf 990883187553255446) (lf 7449927727) (lf 7449927727)) (lf 117656670355484)) (node (node (lf 7046766629) (lf 9372080998813587701818) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656582) (lf 124808529166416) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1711436586065756220) (lf 6936768493214165762080) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 113258758193230))))) (node (node (node (node (node (lf 90119) (lf 1026938371710943318) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 963882477960216652) (lf 15637749927) (lf 15637749927)) (node (lf 1071970524325265550) (lf 124809335472216) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153060609606910140) (lf 936849888300892192) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1812045835) (lf 963882476215304220) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 8053899354) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1549304248486510616) (lf 8560145011103226118156) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3260709) (lf 990899681972748336) (lf 3260709) (lf 3260709))) (node (node (lf 5570224147) (lf 1144016570537721914) (lf 5570224147) (lf 5570224147)) (node (lf 1548475) (lf 1022408384810631188) (lf 1548475) (lf 1548475)) (node (lf 66528037642343) (lf 8559982885914686996500) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 990906280519008326) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 1026916379263713326) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028807) (lf 140752723410980) (lf 7047028807) (lf 7047028807)) (node (lf 17114718383) (lf 120958628315158) (lf 17114718383) (lf 17114718383)) (lf 6845333511))) (node (node (node (lf 1597579) (lf 138546787336199) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1135019264605814860) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 1152999579327774732) (lf 6107619411) (lf 6107619411)) (node (lf 1153061709118554302) (lf 7674737335355692335136) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 9887797105876965343236) (lf 117653784674332) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1532083) (lf 1144039658134372452) (lf 1532083) (lf 1532083)) (node (lf 16980353229) (lf 1153003977508569102) (lf 16980353229) (lf 16980353229)) (node (lf 3359035) (lf 1044939579503476798) (lf 3359035) (lf 3359035))) (node (node (lf 1253525) (lf 117658348109910) (lf 1253525) (lf 1253525)) (node (lf 140200551866543) (lf 124806919012374) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108407095464) (lf 828759098391920660) (lf 128108407095464) (lf 128108407095464)) (node (lf 3375473) (lf 140751984640088) (lf 3375473) (lf 3375473))) (node (node (lf 720663361889681550) (lf 1144009971320422446) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15638143177) (lf 138003474677808) (lf 15638143177) (lf 15638143177)) (node (lf 111830139851395718072385586) (lf 7674566195271317061658) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10604306522))) (node (node (node (lf 188423) (lf 112160789856284) (lf 188423) (lf 188423)) (node (lf 15906250917) (lf 1026933971584057422) (lf 15906250917) (lf 15906250917)) (node (lf 14832672917) (lf 828747003226963980) (lf 14832672917) (lf 14832672917)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449))) (node (node (lf 113811198828687) (lf 1135032458745249820) (lf 113811198828687) (lf 113811198828687)) (node (lf 101167016476820) (lf 1022405085738827788) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564335777) (lf 936849887092932622) (lf 14564335777) (lf 14564335777)) (node (lf 3211591) (lf 1153029269363392572) (lf 3211591) (lf 3211591))) (node (node (lf 10268893333) (lf 10604183654) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1022425977399590938) (lf 4765294659) (lf 4765294659)) (node (lf 2056431) (lf 990896381558767636) (lf 2056431) (lf 2056431)) (lf 3375485)) (node (node (lf 12013854883) (lf 9298086856935755857978) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 124809335242812) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 990895282449776666) (lf 8523817079) (lf 8523817079)) (lf 95666572230702))) (node (node (node (lf 1253511) (lf 95664357097500) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 1144031961552732246) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 990883186882166796) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162391) (lf 990899681301659686) (lf 3162391) (lf 3162391))) (node (node (lf 5436219409) (lf 95668115554350) (lf 5436219409) (lf 5436219409)) (node (lf 94905178115550791936065562) (lf 1022399588314824718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731139018789) (lf 1044956069359321102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424599) (lf 1153040264614051902) (lf 3424599) (lf 3424599))) (node (node (lf 50031738707987) (lf 9297996778346138517550) (lf 50031738707987) (lf 50031738707987)) (node (lf 47834057990211) (lf 1022431475360464928) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941733) (lf 828747003898052630) (lf 1941733) (lf 1941733)) (lf 125353386082309)) (node (node (lf 96218610196643) (lf 9298185936127558189114) (lf 96218610196643) (lf 96218610196643)) (node (lf 52232238784527) (lf 124807723860036) (lf 52232238784527) (lf 52232238784527)) (node (lf 1693419988130267224) (lf 1153049058291286042) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 112159112429644)))) (node (node (node (node (lf 548875) (lf 117656670634070) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 112157702963276) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434513) (lf 15235514462) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438225983) (lf 7010609512704666730528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403029131) (lf 112157702848540) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 138546787516506) (lf 1450033) (lf 1450033)) (node (lf 14564384969) (lf 8560226075896518934540) (lf 14564384969) (lf 14564384969)) (node (lf 3309863) (lf 1153030368069730352) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 112160790069324) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1022425976996937748) (lf 1564735) (lf 1564735)) (node (lf 66527500754985) (lf 6936696429023057936404) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 120959567380550) (lf 3457381) (lf 3457381))) (node (node (lf 10478020867438799962124) (lf 1144009971320176686) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5973352521) (lf 1022425978204897318) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510992464) (lf 8560136009401529499670) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060679708))) (node (node (node (lf 7158066364012550996100) (lf 125353251962980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 9372081008709192351820) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 828743704692031500) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 936836689732173856) (lf 3162371) (lf 3162371))) (node (node (lf 13758505101) (lf 117655797940252) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 139646433362022) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451407) (lf 6493974567954688507918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506491) (lf 936857586492899398) (lf 3506491) (lf 3506491))) (node (node (lf 118208171548823) (lf 117658348355670) (lf 118208171548823) (lf 118208171548823)) (node (lf 139650796044462) (lf 1022435872735952918) (lf 139650796044462) (lf 139650796044462)) (node (lf 892971) (lf 792714904586289172) (lf 892971) (lf 892971)) (lf 3482023)) (node (node (lf 855771350710796430) (lf 8412634134196832010298) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6107553867) (lf 140754334122032) (lf 6107553867) (lf 6107553867)) (node (lf 2023603) (lf 990882088310046746) (lf 2023603) (lf 2023603)) (lf 10604306544))) (node (node (node (lf 1237127) (lf 125354929586204) (lf 1237127) (lf 1237127)) (node (lf 12684927117) (lf 9371972923417646891086) (lf 12684927117) (lf 12684927117)) (node (lf 120960373522580) (lf 990876589812301836) (lf 120960373522580) (lf 120960373522580)) (node (lf 3260685) (lf 140748494979108) (lf 3260685) (lf 3260685))) (node (node (lf 7600842271574581174406) (lf 138546787434524) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228177943) (lf 124806918930444) (lf 4228177943) (lf 4228177943)) (node (lf 120960776274080) (lf 990895281644470286) (lf 120960776274080) (lf 120960776274080)) (node (lf 3342663) (lf 8560226102284798001212) (lf 3342663) (lf 3342663))) (node (node (lf 10805780629) (lf 138549069316208) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 138003474497562) (lf 14161600707) (lf 14161600707)) (node (lf 1859755) (lf 1153030366190682132) (lf 1859755) (lf 1859755)) (lf 3473789)) (node (node (lf 10773348921001831055364) (lf 963872582355566650) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510062301325) (lf 140752723607612) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 1153025968546758682) (lf 8523800679) (lf 8523800679)) (lf 102261426962437))) (node (node (node (lf 1253509) (lf 1144009971319816220) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 117655798153302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 1153018271025725452) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 1044956070969933862) (lf 3326231) (lf 3326231))) (node (node (lf 14026940559) (lf 95668115800110) (lf 14026940559) (lf 14026940559)) (node (lf 103916399648923) (lf 1022413881966198798) (lf 103916399648923) (lf 103916399648923)) (node (lf 1062977070778040516) (lf 6051207677487115059220) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227993) (lf 1153049060707205182) (lf 3227993) (lf 3227993))) (node (node (lf 102815008776331) (lf 9298077843139431333934) (lf 102815008776331) (lf 102815008776331)) (node (lf 98531217821732469624815622) (lf 124805307940896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999)) (lf 10604290076)) (node (node (lf 95668787273862) (lf 1135009369001082938) (lf 95668787273862) (lf 95668787273862)) (node (lf 114912858300615) (lf 1022435875957178438) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007675) (lf 990882088712699936) (lf 1007675) (lf 1007675)) (lf 1135019264605519879)))) (node (node (node (node (lf 1138821) (lf 1144031961552699399) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1026932872743518284) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 127558583386206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 14093884496544365527102) (lf 1153024869437767712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476787339) (lf 963883575726948380) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 1144052852273938522) (lf 7583703057) (lf 7583703057)) (node (lf 52232909905947) (lf 120955675066380) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178801) (lf 1153035865627951152) (lf 3178801) (lf 3178801))) (node (node (lf 12013756563) (lf 1144026466142371916) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 138003474448404) (lf 516143) (lf 516143)) (node (lf 66527500738601) (lf 8560009907512451268628) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457383) (lf 8560262142076933308496) (lf 3457383) (lf 3457383))) (node (node (lf 105014166282395) (lf 9298185929530488422446) (lf 105014166282395) (lf 105014166282395)) (node (lf 14027399367) (lf 124805710594086) (lf 14027399367) (lf 14027399367)) (node (lf 958563) (lf 1153035863883120662) (lf 958563) (lf 958563)) (lf 102265185673274))) (node (node (node (lf 303109) (lf 1144039658738401380) (lf 303109) (lf 303109)) (node (lf 11879669925) (lf 963883577471844430) (lf 11879669925) (lf 11879669925)) (node (lf 14564352197) (lf 7674512144379207122956) (lf 14564352197) (lf 14564352197)) (node (lf 3416479) (lf 120957017243680) (lf 3416479) (lf 3416479))) (node (node (lf 9961448974183116652550) (lf 6845841436) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685041813) (lf 138546787582064) (lf 12685041813) (lf 12685041813)) (node (lf 1576329145188270158) (lf 7969741115451901263886) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3408193) (lf 140751448506448) (lf 3408193) (lf 3408193))) (node (node (lf 963853893275631750) (lf 10604118106) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228358177) (lf 140752723296278) (lf 4228358177) (lf 4228358177)) (node (lf 811051) (lf 120958628298772) (lf 811051) (lf 811051)) (lf 3252619)) (node (node (lf 1297054836503805968) (lf 9298077849736501100602) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893198019) (lf 124808529903696) (lf 13893198019) (lf 13893198019)) (node (lf 1859795) (lf 8560081968405024210970) (lf 1859795) (lf 1859795)) (lf 138549069389948))) (node (node (node (lf 204817) (lf 138549069316124) (lf 204817) (lf 204817)) (node (lf 846773498378748044) (lf 1135020364117508174) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 52232775721031) (lf 828750301761896460) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 1153018272770555942) (lf 3244303) (lf 3244303))) (node (node (lf 2214731791) (lf 139646433361948) (lf 2214731791) (lf 2214731791)) (node (lf 11437512784544167936022) (lf 1022425976460066828) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 827491) (lf 1153029266276384782) (lf 827491) (lf 827491)) (node (lf 3457359) (lf 140752253845564) (lf 3457359) (lf 3457359))) (node (node (lf 14563942553) (lf 1144052854421438588) (lf 14563942553) (lf 14563942553)) (node (lf 11953940561512800755716) (lf 1022407286104293408) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584194661) (lf 990910675210141716) (lf 7584194661) (lf 7584194661)) (lf 3383707)) (node (node (lf 15369314469) (lf 102261427224634) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898132676) (lf 124809335259198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974951) (lf 8560226083593100328986) (lf 974951) (lf 974951)) (lf 102263507845178))) (node (node (node (lf 1384593) (lf 102260621656092) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 1144031961552978006) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108004270019068054) (lf 140749837533196) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178785) (lf 120958628528176) (lf 3178785) (lf 3178785))) (node (node (lf 11879587985) (lf 927843788423544890) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029082) (lf 1022431474152505358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 8559964871516177481748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 7969930296323065118788) (lf 3391835) (lf 3391835))) (node (node (lf 102265185853578) (lf 927837187595681838) (lf 102265185853578) (lf 102265185853578)) (node (lf 927851487757353094) (lf 124806919127076) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584210991) (lf 8560009908611962896406) (lf 7584210991) (lf 7584210991)) (lf 102263507337244)) (node (node (lf 3288670247) (lf 1144016568390123578) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 140752723689542) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072701) (lf 990883188224344096) (lf 2072701) (lf 2072701)) (lf 113258623877198)))) (node (node (node (node (lf 1138823) (lf 8926462042) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 112158239932492) (lf 3959775267) (lf 3959775267)) (node (lf 14027448465) (lf 5903597691702104670220) (lf 14027448465) (lf 14027448465)) (node (lf 141304358887615) (lf 7674728328156437577760) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7453250302387237781643) (lf 113257214492700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 125352379547748) (lf 97318457376912) (lf 97318457376912)) (node (lf 12765696388194831515674) (lf 1153049057351761932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408183) (lf 1153049059767681072) (lf 3408183) (lf 3408183))) (node (node (lf 10182728842672787832836) (lf 113260301779022) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8523341883) (lf 1022401787874983958) (lf 8523341883) (lf 8523341883)) (node (lf 15638233256) (lf 990882087907393556) (lf 15638233256) (lf 15638233256)) (node (lf 3391851) (lf 140752254009424) (lf 3391851) (lf 3391851))) (node (node (lf 87421577519247) (lf 1135002771931316270) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270277) (lf 1022424879364341808) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 1153049058022850582) (lf 974899) (lf 974899)) (lf 113260301967438))) (node (node (node (lf 1351813) (lf 138546787581957) (lf 1351813) (lf 1351813)) (node (lf 11476967565) (lf 1026933971449757774) (lf 11476967565) (lf 11476967565)) (node (lf 14161584277) (lf 6124994649384040972300) (lf 14161584277) (lf 14161584277)) (node (lf 3178761) (lf 1153049058693939232) (lf 3178761) (lf 3178761))) (node (node (lf 113811198713999) (lf 139646433181724) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416491669) (lf 1022395190134030348) (lf 12416491669) (lf 12416491669)) (node (lf 17248788689) (lf 990888684574605326) (lf 17248788689) (lf 17248788689)) (node (lf 3227973) (lf 17181671608) (lf 3227973) (lf 3227973))) (node (node (lf 5972893719) (lf 125354929684580) (lf 5972893719) (lf 5972893719)) (node (lf 175926021685280) (lf 124806919045146) (lf 175926021685280) (lf 175926021685280)) (node (lf 1941731) (lf 7674692292762348781588) (lf 1941731) (lf 1941731)) (lf 3449251)) (node (node (lf 2617548835) (lf 8412643141396086767674) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 127558584041576) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389599349) (lf 1044936278955327514) (lf 8389599349) (lf 8389599349)) (lf 837765197128482862))) (node (node (node (lf 598041) (lf 927837185984806940) (lf 598041) (lf 598041)) (node (lf 1062952877562298508) (lf 117654590013526) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 52232641372183) (lf 990879888347234316) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 990895283255083046) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 837765198806204462) (lf 3288473613) (lf 3288473613)) (node (lf 33539064422427) (lf 124803965763596) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876195) (lf 990906276760911886) (lf 1876195) (lf 1876195)) (node (lf 3244369) (lf 1153030369009254462) (lf 3244369) (lf 3244369))) (node (node (lf 50029725442067) (lf 8412553062806469427246) (lf 50029725442067) (lf 50029725442067)) (node (lf 15369609413) (lf 1022420480244023328) (lf 15369609413) (lf 15369609413)) (node (lf 7315693645) (lf 140752253517844) (lf 7315693645) (lf 7315693645)) (lf 3506559)) (node (node (lf 3154452519) (lf 1144016568389943354) (lf 3154452519) (lf 3154452519)) (node (lf 8707854109071898083468) (lf 1022425980218163268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13872496543863466164312) (lf 120956614590490) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 963882479503720524))) (node (node (node (lf 1646761) (lf 102262634922012) (lf 1646761) (lf 1646761)) (node (lf 105015105872015) (lf 125352379449434) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 846753702068322316) (lf 1777753) (lf 1777753)) (node (lf 3326241) (lf 1153024870511509552) (lf 3326241) (lf 3326241))) (node (node (lf 1204243) (lf 102265185419322) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 140752723230734) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 6936669407425293664276) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 140752253911108) (lf 3539291) (lf 3539291))) (node (node (lf 33537319477275) (lf 963865985285799982) (lf 33537319477275) (lf 33537319477275)) (node (lf 1646665) (lf 1022431475628900388) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 828759098526138390) (lf 8523735119) (lf 8523735119)) (lf 117656804573212)) (node (node (lf 7046832169) (lf 927853681478058060) (lf 7046832169) (lf 7046832169)) (node (lf 936862535504150670) (lf 1044959922079203408) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1711436586065690684) (lf 7674638256163890004000) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 113258758275150))))))
set_option maxRecDepth 524288 in
private def p27503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ae2a7854d013e3eb2834c02b00460eea833c3ef20cb0d341bb50638bda17ac54b506180a611d282fc4d709b22a6a732ccd504ce3992816c027077240b282ec42d0899416e6428d47030e386282cc3b90186027a82bc17b030e313a6adcd5b030e325a82ac01f004205ca300c5e90c011c2628f8708a0a713642be85d703c613ea828c5c30aba17ee2f485fa8d431aac39f86a105a5413e0c08b389e5f3cbc19f504d84363fca2fec5e90bf9386e11c85549b47346463181811b59352621384ad09351b5e39786d6990f12b43084c599a92321c0c38e1a98931a9c62c81811b451a9e0bd81871891180630086a6a0971d4c824c63b0679411e2f48fc50bf5119e23385bca08b1a5435646938eae1a4a821c1f5173140c68188062a08309c413b82faa07f018c81880a8a07b152c12d47159ea61ad2387c7150e7e1b52329c72f0e1d02e602287430ca602e2199c5f30bea09dc199503b808a02e281cc57909f1190e39b864300c519fe37181b70d6619fa805c4172016018a80ac063202a0732386c70d0e7e1d3281bc6eb0ccf1d0c33350358e2e1bea80dc1552035407e0db901f0cd540ce37686618e8a1982818d01d0c8140be080812a9ecf17cc7b3464b829a04ca087c10f0c9540b61bc8406a0570c7c18e89a8a0531cfc35047358e7e1cd42d350278cae1bbe39b86eea04b19dc811c7430ca54086377901f8e6e19ea802d01f200a299280fc4ad0962291236ec6dd203b1d14325501b81ee020280cc0470cd204aa80bc4ad095e28ca80ac6830c81404e354869ea0231224322c0630c8a1bc2807c0630832402e8058642a01b1bbc805c7370dbd4026026828c906f195c342c7370d0920d641a88370101401e07780808dfb056404041778ba212b4213849b0dfa1c1c357875f05ca14cc30c417582ee008c0ba5005895e28ea801c1fb039940061a7834908911ac635886bd0dfd3e0e2f88f828dcf1cfc37346d98e0e1b62727cf0109ce393a799c573095a17447994fff81f602027abc5ef02ca3d5a7fec6bd0d613fee35187178e5e1c5a7c4c5ef063e3e227fcc3191f4d3fde7a987469feb0a3c1424ff38bde0c447c44f8f89b23e3a7f8c0ed01953fbe14783409fdb0da427c4feb8a0216427f4c3b107ad3f9e1d080808ce31d0c3384fe58c8a018a7f1c20d0a49118e21384629fa7122c7e94fe18bea0c9c3134fdf8c7a18427eec5730c213e2e1828ed88e431c8429d47558bb6188a3a4c5e90ba2185231bc6370e911bde20585928c7b17b43aa87590c7a18dc3a386f71f1614b42ff4f9d8bda0eb42b08f9c9fb708bc2aa4fd98bea08bc19385870c5216bc17d4fd7818e100a7eac35f07ad3f4e21684769fa317d411783270b0e0bd42d786288deb1d5c37a46178bd6185a7e7c57f0c2d3f362f487550eb218f431b87470dee127424d852d0b3217e27e5c42f086200ba23dc5f5065218a223ac47b0b5a11d2309c5810bd6174c19186129f930ee41db802e9f8f17ac2fc8fc59efe3f0e2f585cf0af2184a7e0c2110a4513f626c84fc9f7f081c10084f09f7b138c0f54f339e66184238ec63d0e3a14ea31cc6390df93eee2b08fb9895e17ac7db85f90e8e18f437a87551e913ede25783af0afe17ac2ca85990c223d4424c4fb58e961bda7d9c3b5076600ba7a8cf510ded3ec601581729f5f3e443ad4fad89c2138c0174fab8ba212c430846d38e5e1b4a7d4c40908053e9e2b98fa58bd6174c3094fa38b223e863a4874b0e513e7e28f87269be315b46f84f9d8eb218dc37b87550c7a1d1c2fc859909313e6e2b98f998bd6184a7cbc5eb0632184a7cac0c7045e0c941444f9389be159c6f84f7f9efe1d527c8c73f0e291c7e38f853a9f1f0da427e4f8d8a761bec39787209f1717b424c85990bf93e2615182e09f0f086c15182e88c2317ac3084f858812163a7c1c4a50c091b4637a87570da13e0637a8f7f8eae1d1a34ac72f0d291916392864484e70d241bb41e980a2080c13981e89efb1984087c7450cf10436087810d0b793dee15382f487e70e5c1f984229ef300f40a880809eef08342914f738406080412c4e239ee6388c1c48e309eeb2d941c18b669ee70e441c68e1e9bf30e541cb83d69be317d411485549bd337a46fc81f51be137a60fc81fd1bd13dbe0288f6e9bd707fc0fe8dea9ee30cb42c383309edf07b401683789edb05540de4f6b80a60e6c0404f699c7e16347194f678bea0cc27b2c56d04b13d8e16c807d0a491a0e3a286829ec308047b04001801a00040e64f6180a207140f64f5f84e63d6a7aec051040a07b400d80809eb7014410181ee9eb3003c003800100c60dac31f86c58e861b12300c63d0e8e18027abc2e70b4a127a295c52b0c021d1c31e86a70e660b8429b85a68a5714ac29785a705c21cd439f86aa9eab16242034f538eae1a9a7a8c6370eb13d3e2fa830b0ad6181a7a6c2a705913d2e0d48277034d13be26f84ee9e9317ac2bf83af0c22167424c46bb8ec20d0431dc63b0d753d1e2ff852f05c13d160ed8f4389be0d7c27a4f418bd6174c30a4f3d85c6166c79e4f3f8eb21aa63a586a89e7b0b9429785fa9e770e842924f398bd61bd437b863d0c6e1d1c3ac85f90a52184279bc6530e861b6a79ac5f504520bd2799c53b0eb21c7e3a5871e9e6316fc2b085fa9e5f1ad428fc7570ea9147628e807f0a3d) (q (ReplayFast.packedGroup 6 0x8040f5515f89da149a8aec11f0016028a8adc46b026d45660818181023d455e04780b0a2ab021481d80a522a7407432a5151811a03a4065514f9f323cfc170514d812203d40584fa39f4617e28a5c13d2266452608286570cd604aa7f3c0411fcd451e1c780e52015451619780c70661450e36785e0a28312b479c513f9f96113289ec5291f3144ee2d38738a2730a8c3a5470d8e1a13a289bc59f05c144d606c80d71bfd44ce044903a995f039406d8cae9a3b00d401c80371a3944c61c78bfea25f0544164433381da09dc1998742a25b01f403f82d8a24b01dc892512b8b9216fc2f087410e761c5c31b84f90a5217ea894c14b05b13ebe2e78fc31f5e1c82893c5af0b7611da892c07505b1448e10d826ea2430e547a4511f8d9e1d6a88ec1bf03993dfe7bf85fea2370a3c1435119829204e288bc0eb019d44563308668a227023c0b95111812a05ca887c54305f144360fe8fe4a21716fc2fe464f8c9e1992884c075053d441e1d683c4a20b171c30a46dd8dba029a881c5610bfd44060888134a1ff152c17d50fd8a720ba287dc52f0bf543e61128288a1ef08942aa50f58b0e0c9c30450f383b60b22878c209053d43be2cd82d2a1a3189431385af21a143b6046802ea1d70c0c0b28176a1d316fc2fc50818ac24202873c147026543960ed84f0a1c73ebc82950e18bae078c8298ffb9ff60b4286fc2a705ed3f367e68614a1bb169c3a345a18b421bca86dc5bf20e943662a9825ca1af0a8c17150d5829a04e2869c20503dd43462a582f4a19f01e41b050cd885a112a865c15505b143261ac8448a18f0c142ff50c5854e0b12861c2ed02e943061288554a17f052409950bd83b642ee2b384f4a1731b3c35550b7854e16f279cc5c71e7142d63ac86370bf142ce2ae85c30bf1034604b80d0a16308a431450af846608d47e550ad83a6096279cc5bf1e72126429685310bf23dfc30850ab8d7a1b7a854c51f093214c430850a79efe17ea852c34906e9428e2fd90a19fee0b8a84fc42d089142767da8498a1370d543618062a133170427450978e66177c84ac6e50e71424e117828ca1230254064508f8c6e1cea846c20b05b1422e0a58132a11310d401583768a43084c29050878b82140c2f0422d85120a2c11681eca10b08bc17a5083812a0342840cf810bf541fe31886549fab106c1d8856509463f5283ec095019541ee20d83b107f941e62c38754a0ef161c31350758ac217e2839c56506be13ba838c5bf20cf158481690419f0217e281fc6d70df540e62c28754a05f15a42548604a05b109c80dc3ad0931400e1d784989fdb0444099443588ea11cc21a81329f0f08442924f638b0a188a36ac6d50dce11827abc0ed019d0ffe2a483fe9e930d241bc4f478c5e18d279ec04b20e93cce02590729a9300cc81f47578bd63cca3a5c5e90a551d162f48f468e870134838473f803e40b239ec3ad1ead05de2f781768e6f17a479e47338baa3fb2397c20f1ec51cb62578f488e4b17d482046a783121a9a391c047205d1c8626c90388e23083c80d470b8bd63522383c03720051c1618e8f8685cb17bc17244e989ae13a227cc4d909f1073e01b81ce839b00dc0e6435580720d52053c033014d028e01980a2814b00cc05240a9806602a2095c0470255048601a8120816f011405b40bd808a02f205dc0450175079602481e4824700d4091435780720d5a08fc035023d0db6025836c86df012c1b7436b80960daa1b8c04b06e118562f5861489f7136427d47038e961c2a2d3c7570b4d1b963ab87108dc31d5c37246338e4a18ca343c7250d0d193e392864e8d371c9434d46598e4a1962365c7250dc11b2639286ca8d7f1cdc35f466b8e6e19aa331c7370cc51af639b86c88d4b1af435246e98e0e1ba233ac7070ce91bce39787208dc71cbc39646cf8e7e1cf2359c6b30e091b0e35986c28d3b1acc37946918d661b8a347c6b30d9d088e38182228d171c0c34e46898e061a3a324c7030d1118c63a286308c5f1d0c31746478e861a2a2d3c7330b4d14ee391853a84471a4411140638c92018a320c64700c518fe32080628c6b18fc03140158c6a0052319c633002918c631880149f9f17ac7e742e18bde0b82174c5ef05d10b8e2f782e285cf17bc17345f98bd217e22ffc5e90bfd3cc62f48f308c3317ac30c449d8bda1272250c5ed094112662f68498893717b424d449f8bda127a275c4d709d5419602990649fe3014c833464b809e192a7f0c04d1fe13efe2c38fe08eab17cc3aa4fab89be3efa139c05304e53e562c48f949ef715fc7d546298bea3dea0f5c05103d507b602881ec83e301440f8437980a60de21bec05306f90dde029837686eb014c1ba437b80a60dea312c5f30c49189e2f986268c4717cc31146098be618a20f7c05103dd0bee2fa82fa8be317c430440b1807602c20e4c4e303910d462708350819b013406640d1809a034209ac04f026904de02781368273013c09c40cf809a033a064c04d0191032e02680ca8267013c09944f189be13c2279c4df09e50d86020836085eb17d417a42f78bea0bda17cc5f505f113d626f84f48c1717c430546078be2181a302c5f10c09418e2f490629f7b01447de462f8c5e005283ac0e720e70e0c80550718192025c04c8554a0df0de4270834f0b7941b62a78235046616f42198435005d) (ReplayFast.packedGroup 6 0x1a2a949c11902f14a4604880930aa913b62768360a51f0f9c81d528d87ca40ea945c267016d496601a9258a51306648c55287868e13dc1b6528583464242941c085077e029a36ec14d220110561c480db077e021436e841487ef0fc41fb8554a5031614304525387fe0ec41fe91770b12494a93fc5bf0bf549f61869166a3fb16148fe862684f70fe41fd855484e309c413d8554a4f711740955065873641928afc3a122bd40860db90210909443601b813f008e0e4c8865033823e40cc242527983ea49de0df81cea4eb084c10584f0a4e71b247f2800506d5025e04b8271019947b68f681b6a4e309d40f58025019949be01c838b1fc930a604480b68d4f1a9c614817f18612d065a0818b02fe2b12936c25904be03cc058526b88ba2cd2934c0951f59452e06b914aa4cf2f340bf8b52a4cb01340329263851a0a7a930c311120d497e06b8af6a4bb16345b352438a02287a920d24117d20e245ff5043a486410c5c2525b828a050458952599fca495e332811ea4ab03a4929c08d01912d065a0817d15a149465d8818b159d493e06e924d810e028a925cbb106762e72924c0e701b22bda254c4a906c1491e1958608a48b0f3c058512fa25e0b62921c1fd03f22dd2920c391071a2f8280ac1bf20292c2e585818902fe2c0a585cb0b02f62d0291fd11f1f8548f606e80e515b14576330915ca47703b413b829ea473007c03280b0a46f48245a95235857e09620a8c1512467083c16c4aed809201145765231811a03327b9cf7303d92eae8df859097132e245d581f717312e260ff81f9171148be336812aa45b2d8c0bd8b44a457482460e52298b1a2e928d6c5572359482626f9208a44f132c2608604a44b052490ac19b037940de09590370909482690492151183141c28888c0a4471bc4244522182fa037404380a3021f043c0db521f870618fa90ec0230161486e09e812aa433012c0238b2aa42f16ac2db8476a42b137c909c8cb0a06230a908c4df0a39483e106825a87970f2c906c39d06c147ee01e91faa4172f945c084e71821482626f9207918a234c28088cca40b1aa4171520395ba061c58a52018c8e18d28c0c14103f246028ffcbf31812117459951fd8346101a79ec3e51e7947ee085808f1f5947e62b985c71f3147d61cd91f49edf011c7b78ca68c8b191424251f78a7a150c14451f38d921bc28f7c56709dd456e0a6915a9edf012465d804b19ba2c0457f8f6f08de071c0f6820519993dbe0248cbb009633747b791ef009647cc66e51ef80fe01f48f751f5840e148a8f9c13723e300ac1bc51ef809232ec0258cdd16022bfc0f68029038e04dc237c46f08e216f28f6c6790cc2047a7b7c07d00f63dba8f5c20503d947a608491e7828e04da8f2c4f5041a13ba8f1c56d04bd46762e0919ca3c303ac84851dd809e01340d747038e0621a28eac44d07a6112a840c42d0b791d06840902c8e671364399470390c61d0438185bb084a475443791b50a96161442f83af10860ca48db82fb10da056c2ac85f923b73e0424f50978bf23e0480148658b0a11ea3a0c7030b5a47548ed886e8e07219c8db886d10d61d04430886323aa21bc8f091dd0a0e15c426c85cb0ab246d42558733212e419c389847f10ba1c0c2518864a3c34754437874110c221ac28391b710da156443585cb23c20ca442151e18b5e46d42f082290e760bd431b82fd0bf5477e2fc85dfa11e177a8eec85f0b0a476a432c86508911d0643588670a0e15c48ea886f0bb617348da85e10e821c5c27c8363091611ca8edc47b1085425e2ba84d90a0e425a8ecc6e50e8d475e3a786e30b1d47568db886d0ab246d48ea85f890cb46d443251d58e8e147c433919586323f0a432c35306be46544324c878ba2321a8e9c56704b9474628885dea39f12a430551cd9ffa1d847cc51cba36e21b28e4d19b0bbd471e2ef909509f147162c283fca3873e6429982e0a38317848dfc6cf0e5546f62b5830b237546de2b591b6a377129430544918372124426a51b98ad63e0a8dad1b523713b761b48edca36b46d44368563236f12948db51b990ca170443551b7861a182a38ac715067946d62df886aa36718ac7c151b184260b628d7c5cd0bc146b62b985c70a22463c7cc4fe988363fa27a2c56d1e8946ae2d782c2a327464c3ae51a98ab2431a8d3c1db0ace09628d2c7030e51468e8a1875aa3431444275919fa33617828cec51109d1466e381873aa333147c7cc5197860617fa8cac50109d1464e3718590a3230c042ff50e58ace43928c7cf9f0b1d463609b8115822a044c2de518b811a03a40589151019246261d8858921ed004e009800b07ca40ec1b586c18d1e19721efc0eb032a06f21ecc3df0a820f6233fc0e50cfe104a324c6490d81461e27b81e4a30b159c27851838cf606da8c0c0dd0066011c080863f0cc245f28bfc029004a05e28bec187023d1a2e081817b023d1016347866e87ff0ffc20246418c821a2c14c46c386aa1b0c328510980f644228bdc5ad089545e62c3832b0c4d45de29e854907b543de2b690f6a2eb0e9c292517382b20b628b8d023016d02e604480b8a2df082412f4fa38ab23e8a8b6c3870c8545ae03f829e8d731b8c35c51698a82154c12c51678ad6182a1e8c3c707a215528b2c4370b79045e08b808f05de05e28b1c1170b794586080811e8403))) (q (q (ReplayFast.packedGroup 6 0x3c6c2658e36a04b40940db410f810e03740be810ea75743944f053a9820647b27becf7d036d4e9e28385c90bc14e96182887aa74705949d0c2ff27354e7e20592e8a73b0c4c10d82e4a7370c4486b53999f6a1aa49cbc49f272b14e4172538b8aea4e2a9c9c08f02f14e460cb81bca71f039480f538d823205e29c5c40b0b1d46968ce91a50b1d4e2610282828a6b14d439a538789fe46ba7fac1dd1fea0cf238ac21b052a1c54170538589fe4392991c2a926454e0e2c29368a7030bfc45e5323844e4c8a9bfc5410aa6097a9b4c3b126d14df63158904a6f7100c1d486f29437156c2ab8a1aa6f3106c1d883daa6ef241418988f0a6eb350463e81871c254dce0c68e1286970d2c1dd5371929e0a54478536f84520a9c18382f8a1630c1c858536d875e128237bc5750ded4cf60f1933ca6d7141c2c853698836100a9b3c07722514d962d78608a6c72adc550850315594d862888ab087ab0f241ea8554a6bf36f4704817d18e54d768849344a343155c8d0535b8312062c61d5359875a127a9abd29101614d5689d9318a4db49b4047825ea6a70ec439e53518a7a15241eb45698ad23fa2970d2e105f14d3e2bb85909f63009c7d85333864a4cca9a6c0630d22104a9a5c07900fa06f29a4ce011a5a05ec6da4d379a6e4d1e6de818118e51b963728726a68b03dc0de53438a0e2a729a0c09d011e0f6a99fc04f009a06b253bca9514b212ac53b500980a24022277d1e50a4a13ba99ec5c90ae2141c27d90950bc14cee36791aea37f46fc8d744f59f5613c479d84f4a673159c12184f109ea0e847c3533785b20b1a7ebc0c703551cf62c48fd6845f08bc19282fa8a770eb429d86f31ffa1bec39e509d990e109c256909d0eb14cd62e093192172435a856c22721594cce1178628a3270a548c95331821204d2997c5c3265e46fc98c532f8a224b9a996c5d30a3e3d4c7cc85331fe54cae82887471ea6147c2e1855d21460b942cf85331f314ca63b0863b0eb640a419f813d05a544f62e385bf0d6e1ad431b851f227a17ea973c57725cd4c9e01f8071007a01bc16c82caa64b44bc161532383a60722990c5c70a22468c8fc51938ae6155c8fc851123254c7e180821b20a23fdc7f9531d83c63fec829c50320a54c6e18085fb0e8e3d4c18a85d31fe614cc8534feb852a3faa98cc511235d4c5e012802902e547068e08590a23f46bc88f91f8a14f429c7cc50b58ab242d28f6c14123d94a561c09294a4cb01a49325273809649ca930c31924c1451e0a29146a0db17d4836506f80a641ba8e6c5d323990d561c78354a5cf1564973501f820a407a945c0892515004e06d8012a1cf04248735315842645d296ac0db25a94a3606d928ca51f036c9475287871a4a1a93dc13f24f54a0e06d9282a62704f4910527181da49c28bec14122f9455606a9154a30f07e48c350878b92421a241c14d09054c461d28f86a27f049489f52a3828e4a8a8afc20d22bd13b61d084eca61f081c0f6511d83ea44728cec5572339493e0be924e8e6715ec399513581b644d2657c0e7195d1c8e09d87228e43173c39047058bde1c1242dc70310b54c160749304812f03b404b4f6f808a3dba918c0e92461473e2b491cea14b0e548524ff1872e3fc2139c39504e54c362c480c70519473618f91cd1f1142d685a8fa4a5e30aac9785033828640ca985cffd0ea617f2984c4af09394c1e296849c8dfb14a4297914e8c9327d418e89a2890f083c37e448388da04da02fc48300be121a1abc38d09ce02c41de83570c924c0221fc43f0b794c1604691510b1203228f9d1f309094c0e023813f0c854c060fc84e724ed4bfe1f380baa5fb150420146bf841e442416c435587ce104a004c0390d7e190c0048354a5f7152c2a98406879f03d41e79156a5f314f42a58258a5ef03bc06652f5813a026c2aa52f3813a0eea966c0f525994bc6154802ea5df03ec2114201838a08021e0c561075a0f02976c2a305ae404c17050b78bea42da975c2a905563f22974c3ab07814b9e14a8590a5cb0e5c1bb428b829e06f2141c28b0a960a0a137c57704dd4b8e26c85710e39158e2b1860aa5c3150c30552df8eb21aa486b52dd8ada0f5a8b1c0eb20f9458609d9160823304648b152db810a4b6a7a1c51d0acb15947a152db81aa029295ac34725694b6603d807703794b5e01c83891fc94b56044928ca5a705f401980e5027a011c31f901d249d460e8b69182821f043c05252cf81ea4b3a968c3bd08254b3e01192cd879a02c295dcfe50cfa06da922c0f524891b0e1df86c325754b2e1d285670a4d098607f8260a593114c90d42619fca1994090425784ae150c13052c78cf206da89fc02300420064014913ea58b10141b752c3832a462a960c39b06f14afe1e980b0a57b03c405852bb81c20efc05252b9810e029295bc5db25014ad61c1836aa03f04f480f812aa567084c04052b18a82101a957c0d5077e0f9c8aa510183264402956c0852557035481d52a9822204da953c08d254d19fe1c483bf030e222433f84ab110d4a9e07480b0a54b067c36e52a38212069409a52a188261b7c36d86bf20460d54007903a8f7b042409b47bb8f7a1eec040529f8b0a189a8b6c04b22d94a7600c802101014a6e00b801f01014a661c183e30825457680e915ca52f0d2c1b0529580960d1c84d468b8282) (ReplayFast.packedGroup 6 0x4b9c4f8887b284b3fe4a11c3051efd502e31b85fea5cf4f6c4b089eb28164b9c4d8855b284627bc4f693aba65e0a542e685bf238213fc9d554238bb618ac311853d23654b9e97389ef274b18ac81752e7a7b625842ac92e7274a17fa973c74f0dc64b9c27f907313da4cbc4f0540b93d615cc2bb89f127b6258280ac1f520294f3e04280b6a70f0e7c020804d01da121a185c30b22cd493e19c8ea8a3a3109c25590028d570e2c1c783c08a6b40c492742d7a36e041c0ae853505ae1aac2df8a96a1731b8c35646aba36e041c0ae853505ae1aac0838a97150643ec872873b270d1aae0838a9723a22a4216bc311020e3e240b282d70d5e16642e085bf0c722aa47a29359145d14d608388d711ba16fc87d873b235e4c649e742d786220a8c2f785cd1f12059435586af1ea642e481486cf0c721ad416b82d305a246bc19f813d072607e40da8003084e116429a40039e8e000c322474189561d029ddc10124b143ee18090faa70311541695373875a1bca994c4270a554bfe36983c0a51716fc9ea873b21f71aa431b90fb1fe547461809319211e41428e1c18726e5464e18d919286ab036c1aa51bb81b64bfa8d3c0d92515004e1c18012a347176c3124a1b8ab2286a8cdc5c123450d9e2818367210d453e2818aa2a2374f9c07681ac9ab7356c71b50a18546502c8264f718c463dc4312505380fa01d42114757a166476482946f79292141c4a742e184360b821b2c55b0ded0b7e18090a10bf9057617f830111b9041e0ae82df020e0d921b3d19b06cd1c8694b8406820f041c0aec56b02ba46ea083c10705bf0c0439041078eb60c7c3ac86a9020e0b7c7c488c70b821d5a7c4c2ff28491d5e36788c72632235216fc1070546173418f875b20520b4c09487590d9e05748728f451f1213fc17f91af0bca224c2cc859708fe0eb488d88b108b2209c16f88d50ab61d5a88dc56703b610b488d91ab08ed446e2169275225e16bc23b4107820e1704540815d27023e263b0863b0eb21aa418f8f89234e0cf2083c75b20520c7c15185cd05a61b3c2f791af27aa13fc1c990e51502135c39a810708aa3d1a87ec34906c1209e3548fb5104d40de2b9858e9e8f04fc81b440f881e0faa16bc049008e0b5a093c44908960d7409348298896113c2498360904f43f425048238ac24eea323c5c123a1157e1cf844e824f049c04044eb86a6113a1b3c5c10abe13aa0b3c48b099905862c4942282bb0bf418f82a30b9a470c8148721229e0c3430682db02ba058419888f1265a162411282d10d6a3fd20b0c15d05fa0c7c390830d02ce0d943ac81610d5250921b2c31f23f23f0c556416785fa0c7c15185cd238640a4390914f061a26349968589018e089416886b503ba446c19e415d85fa1c84186942902ba058617e87590d523e2410f831f21ae1d8431d82a30b9a470c3678f9120521c848a7830d117a4ca40b382d305a20cf419f80e30c8d057617e830d0e420c7c15185cd238640a4a1487590d523e2410f85390a66435c0ad87610c761d7436b914f02c205940ae898d26520b4c168833d067e07740fb81b5264606c4094893b1046209c4148825034e02cc060836508a6509c90d81250cd200bc1a2863086cb29144118827200a29941f6836706ca3d1aa14c31f0b9a3e647e1857f14a1191e32381b68a633ff43b086af0c72109c25686190a621282a13c42d091611d493dc27308991c862e685bf28391a6e28387328c8f07dc33b867d0cce191c34d81e50532141c390927b0bc950960b290d6a847031c143542182ca4d62a0fc3bf021d505e2c09416a83b0a8c9f7c31f27dd506e1128286846f08dc1238554a833061463154178afe25ea8d3c217051e469a8e9c22923a550562838720a827180417051a58a224692a08c5590bf1503e1eb83a509dd437626b90dd216550361b98350a817078c355902905a14cee283933aa813052c09b50b58ae642d238ec21b0e39501e7b08284a39314448e4919ca80b141c27c54038b8e3f727a8c5810e171c2c7a88c86a8034bd40bc53ff811e4af28a7c3210b02086c8a753fd818e162439e8553051114d629a84a08e3b160c1d5871ca7730ebc9dc53fb818e06b29fcc54b04b94fde91881aaa4e3080c93853f5836206a29f9c5db0b790ad615a85bca663051c99853ed86364fb29f8c0c705054fbe37e931aa7db16047cc53eb8ae615648535199a3321d1a9f4c3050bf9470e355875b23854f9e0d681a9012a03329f2c47708ea10cc1bb4fdb8be6161c7ed516b80f245aa9f1ce3b1abe061c64d53e1865218929efc32b250142e685c939aa71b4bd49c64c45831a31129eec30f216142e685c93d4a10b0c9c842534f852a4d3a9edc5db248d4f6614a85770b254f5e2ed8472a48f161c92353d58b9a178a9e9c17b27514f4626c857b075e1bca89cc301062244e29e7c4ff0b4514ae18085e906220a8c2ec852aa79b3d4c29b53cb8836133a9e4c1452441168e87288c88a6f14dc2d182e0a78f0a3c12d53c5862e216a9e1c18118bd4f062fb862ca6a7106c9a953bf854e08ba9dec3251fad4eee1d586f2a773160c37953b78aa6096a9b5c57126d544e62e6913889fb0d8c27e53b5875a0f0a9d9c15b093d4ec60ad936ea75f15c428385c909f5480687288fc85ab0b4c16a82a5009248040f253ada75a130c25f8e2ea75b)) (q (ReplayFast.packedGroup 6 0x3ac145546d807a138c2708095021600baa35c1a5023546f62dc933705860b1412291bca4a32c9459a84f716552ec65d88b5d031249448fd8b089f0714fc7c1546585ae220a8a7d46717d92abea328b64954f307455384df0a62453c5575131a2620e4c1c88bf8a26344c46055469870e0e1460543cb89be13841e5546797fe13dc5c8546596b213dc5b8545fa8be3072a31c38d07262f8a8f5c4e323d551865ef84e716f9517e5cd84f717ed51760b6816f1f59413e827940f830e05f4581540d842251529d2c63720a14e6626f8213273147568ea8360a7330e84291504fa09e2c129a1c3cd06c14bf6270846b06f14bb65ba84e717194ac60a481bca4d3128c1b0525d8186100a914c0e901012ace9148c10954f2a9c288850115652a9e26f9343154d492e2c68baca37b04248355199a4962d728a1c0eb037945065b8925d16b541fe5c084e717c940fe2db9035873e112a29acb6315aa2d1406e81410a69401e005917c9ff704449344f1b88d60ff2787c3a3200d33962ac8fb895733a6c77583391c752ade29e92fc95572b8c58e818716e52a7e2139140951b15842df850723ae41d2537c53d2561289678d8ce507ca3c3a4f9cce107d23c324f6c5bf13d926867908f1307ca33aa4a6c5850762101a19ac5bf0ab215cc2e3894d13420cd48e049a18b7e447a4a6c5590b7e450c93f4341852a0d049ec48d3809e014c23e4823a1ce11da3b0d07f20750fce2b68fe887df0e5c1f9842307de1552382c2a3062217640f1859f9ff63e3a2cec3b106b250322bed0351f1d14ce20d84cc8a6314c44a6426d8afa09b2298c8d3153e27cc546816505fe14c418a85331ffa1d847e18aaa8a670c5417282e30a6616942cf8f9927321d62298ca9f13e60bfc5468165157214c441185db273629bc3578ffd084e18e43a99359144a4e9481f4531953e27cc546830f065626842ce8a250a624e9455b4531865626840b287051ffa1d4c17f85308b3b2a340b287050d5e18e410d82ff284216742138a6f0bb63f4c09492ed03c62aaa81fc531156d2a7e4eb903f153e46f455b470b82b61c2a81fd43915712a7e46989a1064616042e99199060a14c62ff85310bf9294e1d791d1207e0fb2413c18718f114c62e18a9f0ac23d1451242e9895a109c298882705d21d642998618904717bc55c928114a61894304862b155614f42a4856f0b0e2adc26c89a10602086c189945d0e9e1d1c4118f53144a0b84a07859b151a2a7c2ae93cca8bb086c55584d90bde414454f940f144a158441185fb0d5a166c170540f89460d7ca079072a6db109c9b6545b872e0de2a2cc61d02313e3e2ea8f8ea143175c8505395862a12b42e8842705fe0594250853127294f362f785fb0e9e1d1c9e692e6a8af1804173545589be148a9dac5612769514e15c844ea637170c98d5451863e3e9aa27c5590bf544de31c875f0dfe3ff418a913684db0c7482681e3208a09b2a26c20103d60814161544b855a08cc17d54498592511e162820b219551161ad844e9f1f15ec7c75309875e4c22a21c08f005d51062c0831b0c314fbe2d2859d0b320c049f7543f835202540d6415d82ba220c18289fca66f00fc01e82c68d7301c401f803d00de4cda1a0c6b906813d9611483071ec950f6288943aa02b012480a528b86024a2aa1dc2950aee47028e3c5cb06d215ec8e35439865242c238ec5ef0e3950de29e83fc838307040e6470d8aba1c348595163832a458a7c2cf850e7950d63a686cf210d50ce1808315214d471e28191c6a47f0c6491f91aea287171c8a1874ca86350c426284c71c7950c679084c91c5d50a608389dca1531bd4854541d820e271a9f4c10713e93d061b983fc9cfb0c647a04e5f860221fa667ce7d199e099c72f53b3863e25929d6c0f322ad4eae18c8fc3061944de30b86150a6644da995c28f05114b9e10d93b89f9f12bc7e752b38a02251a8efc315265546ce28e8f2ca27b427485950b5863242d284ec7470a3e3fe2820c5010e651f463e890749eef0a5418083132096414279cc5d328392a967c093e893e311fc9ea439b87363dda4f7d13d067d27b62e485590a0e477a4f5c559275e47642fc49d7864a42c24e6c57f095e18424e0c5070a022a924d8c3fd12c30e641bc48ff852a0d9243dc5610b3a1654820901a8fa33e849ec4481874a4aca186c8ff13d64b9c4e689d7090227c42b9830d13621f3e1d6909c89031204380c56b23650c36240830d239d12d61bc8406890327bc9d9887b060a06c479c89f125ce27343e887cf138226c42b085ff0e9e1d343a986d30d9e18eca1a84c309924eac4f589ed12c216fca1885870c1216b48d793d50892146428d834309020d4c14b858d273e190c9d683c10e0212d24e0c87b060a50a4a1989c125ce27343a386f523a2275aa1ad17912c20c5c19f5433a6a64eac4b053b3a5ce27344f589ed0ab216fc9d58961276626c49a989d7212e27029d9c9d72756258479c89f113d627b4a1885bf25ce273421383ad285e41d44e087471fae1bd49d953ab93da27ac2ac93aaa12f109c2559096a86315641958961275715dc9d5542f8956419a7aac0c70e7a3d5420e8378a85b18dc8594f39a5ce27344eb8427095a3ce44f6542b875e15fc84e52e7a36e4b9aa14c5fd0b7e27b2973c9eb13de15649734f978ba63e5a973c9ef13d6) (ReplayFast.packedGroup 6 0x2bcc2db800b0a8a1534059808f259a100c139847d161a01045c68b9f981e2fc422f8b30971b15142a680b3080616ac3fa8b15181e2fec5988723123219b40cb945d0cb218245eb89bb23762dee1908aa696c7002c2a685b709be14fc2708b63207e0d8422584c707b52d8e059800b0a8a15341e5840304e62d8c051c0a317fa0f945f94b638016110413985b70b5611cc3298b2916891c362e1870c968b130c7c18b4496532ca48ff4b4594760c142744b299652115c22c8b2a96532fbc22f8b2e8ca7052488044e989be28cc51a8a3b0aba170c2fd874f0ca651dc274460381960114059800b0b5615142a685b709be2dbc582803515aa100c5b3827301b60f9c5b28f7516d611045b484730286115c5198a3509aa2c34563818d16be180c51d855d0b8642cc3a7865309d21404282900a961b137c270808f07a6433c95f4af3809e04445bd4ad587962daa3f8c5b709be13841d091d48197002c06581df888e303a065c00b088e2dac065819f8996304a065c54d088e02cc2a2840304e6028c22285b70b5609cc239810b0082137c29f84e309c2301c5f88457146a1fd47d6934106c201fc1d08c1109ee07b45ca40a387ce0fa45f6400b80162f92008d1530145002e5b18011161a137c2218be300160e4ca48400b8016067c5f0400b80222c340658b4508862f8c5e98af302162ecc2048be7173e002c594804f23f62b54242902728f9002e0088b0d17a62bcc5f383e70a8a10242a6840317c6042c5cf80d70b5616dc09484770fe2121402284e30dd61bc481186671fca04ac0f9800b03da02dc0ef8b8c81972ecc9118be3249a128c065819f897e2faa065c04f00222c3401e81091f5a020c5f38be1173e032c07284850dd61bbc811867b251e06dc579817d033d49365f3922317c62ca4a46810517d612fc5f0922d871e3d1a5d9c01117662c32911c4bb17d5487e2d585b722fb013c0298478a1db01348764be9a21a488a4a3c947125e0da44904bdf82123eb25e9c04d28d92f0e270945a976705142218be2973f2f9c0088b0d007a15142a684e108a6523422b8b2917be013c998837d24ba3eb2008c01117652d8e90f8b6296f7138c270803b288514d6101843584ea3ef20cfd2a715a9032e1bf838f07064bf45f140bf8a9e14fc12d4011817e032c5cf853516c6067c0a086830cc20cec5e18435049e2dec3838011023d10d60658b9f0a6a2d8c071819f017e198480e854f0a7e2b54051800b2906096a0fac1ff22d9032e0fa80cb033e52145b1419f886a07d40c38ad5079e2f92065c11d0b72032c56a824504920b22065c0bf203a032c0cf8af3010a028a0cfc435017e1984026809517a62d8c0a0811f01fe04047d68b2900de067c0994bd382aa06549a240cb83ea03ec21a80bf0cc216ac2db805701ba035408f8b6315e603fc0808155032a025459480cb026a131c1fa84728c8309dc9424435886a14d6a4281f4886b2d1408180bf0cc22d8c916948083eb02fc341811d006a16dc2dc84e309c247ac5c6804917d207d45cf81f7249a2d8c0a0833917a61904131826715e601348be8435007603a4046802f28d6032221ad17d249a47ac5c681f5173e07dc0248435006a14d28bec1f5173e47ac5c68035009202fc3418be903ee49345b1814106722f4c320826715e60134131866109c61384942809500da03a40178ad501fe45f2320cbe1292610d4320524d97ca487e2618beaa42b03c4334c155272107d605f868323d62e345f4901d242a2bcc3348ad5010a07d45b180f7243e49340515263a606195a926c15503024e445a2521f83ea2d8c07b9215041e47ac2a2854f24c507d690a8af30cd22b5404280bf0d0647ac5c68be9009210d480e8035028251fc0c38b7b03ea4aea334c2450cd148568f58b8d017e1a0c5f48669009a02fc80e803f048a0aec56a8bc3031a4574926813b168a3fec5944669817e1a0c8f586689e3705549a246698cd22e325f4cbe101ce03845cf8ad5048a19a688e8b7a886b0dfc21a40bfa3d602fc59486690e4652345f3443589be525205fc0bf291e2e7a05fd47b17a6052c5c68049006a15142a784e1051e07dc90a8287034a04e4099802326ce10d403c80bf01d603bc1bb8b6317c22f7c0a0921e886b052ca3d8bd30a9e15141479215050e069409c813300464d9c5c681f7009200d426f843516c605045f44435829651ec5e9854f0a8a0a3c90a8287034a04cc01180cb02724d9c5c681f7009200d42d58f1b17c610d40a183f50c7e0e3c5f04f1b8a8a15342638f1aa6cf16ac06980e701c6032c5f08b6307ea131c21a5215a8f62f4c90a80d301be038c06c8ad516c62bcc046819b019148565c681f726ce51ec5e98b8d009200d426f921517d318fc1bf94630a422fa290ac14b028248545b154958a424902a3dc30f28f5524e26f858d292314745f4548f829648caa46c45309c2116422f8be312c22f7aa45c04903f218faa31c37f28c60e1c97ed2fd17bd52262dc82430589521e2618448a90b132c5f55483857e45f458654818282047aa3fc2431786062c051547d810a138494792ab17c20f841f492e517bd51ee2d585450c120c6455346bb8d763f0aa3cc0d701c62bbaa3bc5030a0214c2553d1b70c5a2a9a7d0c5911f42513aa3ac19d03792a9e26f851d154d51ce271820303d951c60be8ac2a8df)))) (q (q (q (ReplayFast.packedGroup 6 0x13a45e98af323f6014c90f923908020ef428b8afd03be2d143fa451780a62bcc5f391310eca1dac02186910d3a10645fc8bed165a117424240438086137c28b85030a1e1d9c03145178086137c41687690a2e018a3b5c4df0a22141c416476580a62bcc5f391310eca1a4434e848917f22be45f783e508251d962a6854500a61004028804315e62f9c8988bdf1712018c3b2876b0ed22e848a74bdf95e62f9c1228be889d32eec03e82bd09d22d340bf8bc689d330a491b8bbb057e30a490484e89767013c5ef44e98016180c898807d0082138c2708c0b09d205140278109176600bc0468afc89d301f40058b3509d2407c229912097d3301c5c08be9166137ae1c78413201a1212614c00b074251541098bba983b01a4a2a4bf781c603745664beba8d22fbc1c98bf497cf051409e8b2e97cb11743224ba18b1a2bbc1f28ba097c7012c0248b8e97c305145dc4bcb806e00cc5644bb3808a01f40058bb3036e098c33b867d204644cc1f0827317963f9401b8b7f25aa2df25e5c1f31f7a410a5d9d02518512c16072925e95ab15142a683fd246113a65a98bff166a4e3c0efcc0b24d62fd2065c4df143a287c2888a1480fb002c27481df01962b5403e80eb0b5615140de819d0c122c125d4c10710e92c168db862c95ab077c26184e88197032c27481df09862bea291c1051e8d077e065800b15d6077c9cc8b5c83bf2b540ef4435862a0c320efc1df16e22d9c1c88b050a462b1c0708ba9086a050c5ae938716d110d621a8b570a6a2d640248b7103fa00dc020863f0cc22ecc8ac8b38976714d45ac80ed009a3fec59082cf0c822d825d4c523086a02fa51acb610a6a2d641678b208a47148c953443596ba2dc456a8b6704160afc15d8b05146a2da40a18b6b086a0f4c9534435806a2d7c1c8854f0a7e2b1c12e80e1031a4574a45843516b128d602680410a9a137c29f84e1073e11040ac836124520f6a274c0cb16e6002c23c8ba9176613a42a2800b0b5615342db84df09c2128c1b0839508e60ff45fb8c03181a30641f18a34976713a42664ba980160f2c60944e9898e13a25b1c3f504e513a622084450fe201042a2854d0a7e138c27083db091644841fe8aff009a02348a8802f0b6e16e40cc8195023512a61ca926888f3484491540cb8016032c25484e9001611e41f0827309be14749048b4597fe0f945fa4479801611e42db83cb098e112a386c31f154d11e6005860307c209cc059804108f2013c0848b6320d511e6005844507c209cc2db85ab08f2137c20485450a7e2ca426592270c462a9c2bf870c90bf517c405470d915222c445688af0aba4692274c3e104e62d941f48b6e8953032c25484e88db715142a684028a470f4c5b544e980161c34059800b0a8a1534274854d0a8a02cc20084df00161b6c1d08523016615142a78211040e2e845c7828704ce217a36dc0b30a8a15345a2840117ea137c36d44a9819602cc00585450a9a137c1b184a924221c342008bff0db7227436d889a8e1b137c270839d06c20ef48aa870c971b03e40de4b638ca616ac2db844508e52c7609d93ba8e1b180c1e58adc89530d8c06580b30a8a15342048401163a002c5b584df09c2226c5b184ff074212a438688a296c7227426f889b0db62dc258ec54d06c6151405984090802032c0058b1d06c62d8c5c6848b112d2e3644c8c0f0b5615145cf84ad154e21240cd860896c7303c1b185ab0b6e301c2398457112d2c762d585450b6e11048db88a3098611cc3118899112e2a9c54f88a08fe316dc26f84e1206a0d8236dc5031141067e078828a8197002c065819f16722c743f88b6a8173104c05c86da8fe3180c5b380db09be1384220844707a62da43f88b0506c2050c5b8803503060e545af8b65049e09241f28deb22823cca58ecac7209e077e2238b6a833f032c00581df033e111c58e4b55983a492c6014b1d801602cc0cf8b55163a2e342a683cb0a8a10045b1800b079611045d9818115b62b645d48ade9767002c1e5844116222c645898ba987ca28d25c6cb55088216ac2db847296c72b5c0c08b0e96ab0f2c5a2c5450a9a13a258ec00b033e0f2c5a480b3168e0f945a3854d00160f2c2a2840108822d2c2d585b708e62d4451ac4571689067e0598041146a09cc0cf806b06fe0e7c81f906b01fe04245948c071e8e2cc20cfc53f0a9a137c2708361033e0f6a03ec0410b6e137c270807d00f6019c03a8157024e0d8251ac54d0a8a02cc203854d09be14fc270839506c2106c1ed41df8166002c2a2854d0c06077c274c40304e5077e065854d0016180c2a280b308022d8c2d585b703be13a4222844708e62d3458e83bd17e22fec00584df09c20d841d092d50cae1bbc60384df08ae28cc51a805f0a06304258ecb1d17da2fbc5d98f3706a92c765fd92d50cba1a441aa8c0689d3002c0ef854d0c061514059840116c6137c27084e9163a0e7c1b083bd169a2fc45fd80db25aa19743489298963b16dc22544e98b5616dc005844108e646dc2618bf7181a2d5458e8457030613a20efc60316a22fcc5fe8b8d1796077c58c8035181e11043f88c09182e050c127824917062ea40fd858d1e792ece06d9132971b060c0ef8b1896c7180c1f082730145180e26f84e1073a4d0a065c0b3001615142a680cb0c062d8c04792cd080609cc05185ab16c6) (ReplayFast.packedGroup 6 0x142208c108743018c03e80e501c62e8a031c3a10016001422084450fe20ef403e808715ba03740318bf107a60f2c5a640638016001422083a115ba14fc22287f10a9a0f6c03183bd04e62d8c1f0915515f50f4e03e800b000a11041d08add01ba0e7c22287f1281a30440438141006a018c1de838707a62bec96d901d29162e548f58bba87a7002c0028441073e0e84a068c1115ba021c03e8041009a14d47fd8b9523022cc21e5c68b0c9e104a1d0c249048a0e82065c00b019600121d0c00b000a11141b8c5b90591077e1c18fe4819711045fd40878016001422284411629018e00580050882111403e920304922c540058005088201f40c48bc6800b002c00283a1281a002c04380050742137c270836107a6153c29f920f28a9001600284a903be001403181f9019601f41b891eb09510dc602e8059160e2b2c0c383ca80c7032c002805d00b212a403e8b1b00c60aec5e6818906e22b841e5d15d258d0dfe076864086e312a400281df80c609148f58b888197001425482bf00c747ac82140058016021c2238005162601f492d84a906fe010c005808707962fe407291310a2e2d2c0318b0d15b5018e002807d0016021c1e5925b16262fe4072837f006a302c5f7916d0cf6061c0db40058952002c04383cb22620dfc02181df00fa051400283bd088e018c06583710c8a1004587845716311006021814506e21914904818715ae115c56f40cb810e002c1e5913109520dfc27084df000a0ef4223806301960d8403c804303be01f40a285450a9a2c3495380b10802020c20c80350a2e190c5a38ae90cae4a3220cc14509be2c3c5818ae507ca4b5432b865d0dde190c3488485091200dc3fc841708b617748d040cb808601f40a2800b07961bac58880350c89018e00583cb00fa2c14953923c800b002c04383cb00fa13a4043800b079644c40ef837f000a018c0658447161d032e1e5844716220f8c58c4063810e002c1e591310952077c1bf804300fa051401a863f00c6407433086910d3a1b7c1e9864520221bac20c850701951b7e00583cb15b22b5c94c8ade8d3b01f40c38505a00e0292209c17d25710dc601a803700661a745604043a3d62f8a002c07d028a002c1e5804109be0dc428286eb08261b7c34886630dde12240218005088e2c3c01a868b00c62d1c02292191ff62bd2002c6bd22da00141b6850309461f8a375c00b07962fb422b8bfc8a2f05ec28b450580160f2c03e84e981a62c1491e808d257d0dc60a284850dd61b1427480e501c62c145f68ba306e214d4a3344e9890a1bc46f5927317d90dfe005837f010d077e03e81450016021c1e584df09c22ffc07281df04e60e5489083e106c2114c1de8dea83bf01f4005808707962ffc072814522622fd402581df15c200cc27492ba83bf2fd4025807d0016021c1e58bff01ca05148988447163600d4322863f03be1984579868b16a512a600580870a0a12a403e8be1079644c426f84e1088e2ee45db8acf161203941e9803506c20e545da804b0c8a18fc22e8661164e1a2c5798b3e8a2f040c92c45058a9e14fc2718bbf03fe07f40fc8b9d16ee2e2c1218f72895312a45df44e980fa002c0c38447163512a6043807d001612a40c38447161112a6005808700fa03740198be106fe460c5da437f89be13842544087810e16dc225807d06fe062c5e382bd17750dfe2748adc810f48441bf84e909c6021c03b80fb03da1412043c07d0a2e051426f84e100160dfc1ce8361077a13a4271808717ee1dac0f681f315ba1d9490b912117d648646a4476580fa13a41bf84df09c2002c1ce83610a2e1dac56e8f611796138c0f681f300f607c40438bf7028a0ef42db844b008204245d981330106030405287690ec91dae04384e90a0b2b745c4807d09d22fdc28b814509be1384005837f073a0d841de85b708961e0c90b912117d62f8c6a440878a2e13a426f94730ed6013c029921f0f121e143bf925103be1174282808715ad1dae005837f073a137c270836109d201043b58add010f51cc03e8517028a137c270800b06fe0e741b083bd0b6e112c01980dd0f06485c8908beb17c618fc80e80a525b6021c57d8bd316991e0e03e80dd0066051400580411766020c052901d18222e541c9948a8ecb1d94818476b8b6e07cc093476989be01143c1878715fa14043c5476587262bf426f84e100160e741b083bd17d609cc1f091548a2f1d9428b476784263f9a3b2c00b27322ee228bc5b700160dfc1ce844b09be13841b083bd09d22b6c03e80dd0ed2407428b803318161d945f58b930ece522a3b4c0a525b6021c57c8bd316951d9e2a7853f17c20af415f825e8ecb0dfc2748adb0a2e302c5f7807d01ba00cc26f84e100160e741b083bd0b6e112c02080510ece2be40778bd31696021c052864d0eca049a3b3c0dd0066138c96d864d03da1d960f9820517c245b228bc4df09c2002c1ce8361077a09cc5b183e122aa2be21bfcc0700fa2fec00584df09c214fc274854d07b60d841ca837f0fe2051428b84850de21d940728add00662fc40258fe503fa2eec15f8b808ecb002c26f84e10a7e15341ed83610742304228bc00b09be138429f84e90a9a0f6c1b083950a2d1a7656482bf159d145e5f88457181d13a603e800b0c0613a40728bfa89d316dc2258c290016180c03e85450a9a)) (q (ReplayFast.packedGroup 6 0x304065816900ae2c840b5c4c1166105a65b484c1180d015e06f80d50002015c02d8005025a2bac5ad8b65010e14d41a3845d155e47cc1b7412d8996130460940cb8182010c06f80d501c200042a2854d16ce2cb457b8ba317f214d40658bfd07fa04b2065cb91033a032a096c05b01a6002c83e8b488183010c06a80e100b600141a985b717862cb457b8bf917fa002c5a48bd30899010e0008ac715c6130c56e400b88b2148a000c05b000a037406b800b000248f455f80870a6a2b84565804315ae0d1c27b80c1158604b4562810502d20dbc202921a82d3010c56b845f15bd04b6002804315ae0d1c5e98ac115be117c962872281830374000800b247a021c57080d7157e14d4565804315ae13dc096804d1ff60302096c00509be00fc0b4882a8183000406e800b01ae2afc29a8acb247a021c570804315ae13dc02680050b5616dc2a785b909be2b14096803d028e030456882f9061a0b7456981a5254611cc7878209127a05a62738ac8818304b401e8bb30002037400580d7157e14d4565923d010e2b840218ad709ee001426f82431592139c06081a5127903062d585450a9e16e426f8ad305f60c3449e80c10c122dec4c8412d81ba0004562800b01ae2afc29a8acb247a021c570804315ae13dc06985ab0a8a153c2dc812d048605a41e58ad305f60c34304870c82d3000406e800b01ae2afc29a8acb159206fc002923d010e2b84560810302f6010c56b84f7068e015402d803901060054319868f0ce64a1c1b7816b09562b7a096cac5158205ec29a8acb010e2b842a785b915a20be4096802302d22b4c0d2908b29120b0a0b4c2dd061a211427b80c303ea2b5a096c5351596021c570804d07962b4c16e8777061a21147d684f702622f0c56b40cb859e2f52031c211007616ac2db84e104ee2b549608f6b02a611da000c0e500020014005824516fe018c2738bff0e5e2eda031c0e5001609140008b7f160a14d45c8804d007602347d680ff0492015c0318bd501961a1c33282cf165a2bcc5d98b0b023e2c42065c1bf00b2073a031c00b00c6083c072824500022dfc5828535172206fc026803b011a3eb407f805700b2034c2db85b904ee0f2c9428ad5165a046c7bc81cf17fa0e643408bf90cce11640954063800203945db400181ae00040058af1041e09142dc8249225d0006000804387ea07d2000c00b00020f3c0268af3007602347d680ff010e018c0218b3080c716ac2db8af308fa002c026815b007602347d6853501a63f84066816d248e2a9c0318b95182213dc5f84063801609140028353061a482c26f8a6914f60c7c2e982a305d10006026803b011a3eb40058535010e091402a80d30b5616e403180011fc2033413182770e4a032c0fa8169025a491c5ba8b7d16f20f4c553416981fe001458f8b23164a2cac92881bf068e461c18681690d1907d627092e4825b001406584e7011a034c00080cd00163f84026803b1f5a14d42d584df176604c49238bc3154e07d40968b19160e0c84587412d811a3f842d580d3019a491c553800509ce013401d8fad01fe14d40964321a02e13dc53d41f584922c2a096c05700b2137c08f865f0cca19c43439279039e2cf45cb800d202e05aa065c00b011a018c026803b1f5a03fc29a8087048a015c59a8b9916a62e145d98b1b02f6047c332868722390006031804d007602347d680ff001614d4043824500aa015c02c800500720fd40658bf5166a2e645a98b85068e2ecc0df8b1b02f6047c32f86650c5e1a1c00040cb80160914046806307c20fd406980cb0a6a00142d585450a9e16e459e8b3b163e2d1c94381bf079613dc366860905f62d0c1868689154e0c848c340cb80160914043808d009a00ec7d680ff00c60f841fa80cb0b7216ac29a80d3000a0d4c2a2854f07420f2c30482fb03ea2a9c064812d25da139ca308b7907a713dc21a412d87ea013401d808d1f5a16ac2db84df126612b44948473025a0a6c78743cb834a09dc06443a1a48a2cc20fac00b048a021c046804d00763eb407f806307c20fd406585b90b5614d40d880570a8a153c30481a905f62a9c5d981f5161e2e3c5be817b07421a1c92b43a1a60200120fac04d007602347d680ff001614d4122805500ae016c002834703ea2c1c0bd8b9b0742197c362836b08ae13145c943a1809a00ec0468fad01fe047a0fac005068e13dc943830d0d8e05a418f8b7882d3001401c84df037e139c318816914f5032e2dc800b0a6a015400280390a9e137c5cb8b8316a22ccc5f98c17037e0d1c27384f7250e24f453d86c7034a18c417d816913c1021e1d2940c80c70234026803b1f5a03fc922806280fb0d1c1b54063801614d40698b950086033413b82cf17ad010e094805700b600141f083f5173e2fc409583470cda1b241b5400b81c60394a3c8bf7174602349228ba4800b01f40438141006a018c0058005088211143f883bd0086180c5fb920307420f2c1e986790cf6032c56681f515ad0f4e03e800b000a111422080430c06480c0318bf7010e05040db43cb8086002c0028441088a1fc420d82728743137c28e83ca8197407433085048087010c005800508822eea021c06324220e840058005088211143f8807d010e050401a83bd01960f4c1e58391091644845598043201d0f4e03184e303e607b45c443cb8016) (ReplayFast.packedGroup 6 0x129e25385688ce303549e74665832a4782327c1410cfd191e18893348c8317a486e462f8bae4c72207c575081d180e2e091c88bd717b49dc45dd8b7e44e22d3c5c1264115ae2e093188a770c64996452d80a24992293c55b273d0296812928e801f064c8734009877e002432680a5000e003c01841df81ca077a1b5c13b0202117c1b5922e8a2f500c384919c8a0b05142f14501883641ec1ff930522ed13de04692bc8903005c24044e988be407a254c0d727510dae32c86c92076003c1b5448981620934948407980f201dc292447d8b9615d41b4850709f21c3c1f54473818e1624192909288d70e241c88ef284cf09a41338e6288c732fc65c826519a51146218817286af35140c38c828527009c015817884630c1c16141eba49e38320b5d11d106e469a096c2ab0591031611880c5013d01ce3578ffd0c721d4c24f852d0bfd01067c486b126b100fe23591f122b500c601c83bf0712426a00dc53d0a96097a00bc0170062006c01f87c480370d5c00b80310f7e0a8c020801b060215742e190a302d61dd2020c357002e00c418887be80630c5c0398357008242f43e6801b264e0bf482887530c761d3436790290e8e1f5c2e184d70ec617a401886b90542173416982d1235e4f542d3833d027e07dc1c9845505261912039c01b06020c4c03985bf0d720a8498582e080e7010485e8831263e006a038d40b0e5101b62df8530803704b402090bd107a04b400b87cb052a04b4419801700da01c40398527053e04b40388017003607ac3e5883b0a02078c72a4413884e127a200c31121410f4e2b5860484db086c136436f83c63e3a166c5ed0a75073e2ab831b0b023fac7cf8fc2837f06046dc416b82ca1f0a0b4d4110e8e147c309406f87d2455201ec5730b2100ee1478f94803b011c58e40198632429a00bc12d00de007400b860d00e201cc00c803f0c5a149c0b4803d007601041b78c9f1aca3cac25c84c11e5a113471f84ad085a061c3be416982d2140c288883882d320bc283882a807f00fc02090ba803300fc02090bb025a01bc00b8019103a0cd4412412d807a0104252844f0b761ae2037c01d002e00f4020881f00de203c216848b089901be3e785730a61007600b803d007600fc020807100e600743f48565094605a4418401d802e00fc020807100e605ac00e87e50a4a13ca00ec60d00de01b401e803b0062007401f804100e201cc2b284a308a20f640968409098a106c293882f100e0dd40df8c9d28623cb46b18f011e26050406e851b252905ae00b803d007600fc020807100e613940e784a302d311441ec812d098a106c29381691c9e3cb20b4c60d02d205aa0e7c5c109ae005c2e383d308fe122c0e787390c8e1f9a0e7c7dd002e17ac28f86e10fc2073c21384630c2a0b342d343d3807a010422884a50fc21fb454f905d0fb90dbe01d8041193e3c0c1df8f2286af0a9c35c41e586320cf200cc81d0a22206200bc1e5002e01bc00c807107a61ec4200813305b21e5c1ab85af266d0d5e3d28f631fa618ac3d087b70b7e4ca200bc3d30f621e742008017082604b43d087a5075e12ac213876f06ae128437f8ffd06dd104e0378019094612943b787a50f321edc18285bf0e821e840998fd2802f01bc00c8017003a01c403985db0f560de43d082d906d21dbc0b987a506ae36ea1e9c03d008245e492385ad07a6104a22dc5590bfd10d625d8622883316ec2274401880243d4209c03d008210162d6844e880300f40208fbf21ea16b41e9c4bb08990f2e2dd844c874337b471884e71c3d0dbe9d0879686af05943cb43219a2a4f0c6d442dd9862343c0be8cfe83eb031c97d930c8023021406a8011279d079642086b905ae0a9c3ed41cf8fba12b43f041bf906a12c43fd416b900a12c43fb416982d212b4255880282d3205425787f2825b00f402080cb8916114205ac051009a154c2a4828c810f0e5487e40639ec60dea02dc4390b79015608388d88087021400892aa802b000400a8b21008600141a9854d0a7e05ac59680db15ce4a9c1eb84c3166d005600a812d00a9016600283530b6e112202ac04300aa00141a9854d0a7e0f5c9538bfb01b62bea02ac055002a00141a985b7097a113202ac04300b214fc2a6800506a6034c02a85b90182021c12282490585016600a80430a9e16e402c9215011e042c15e82f502f1016600a814f0086034c2d585450a9a16dc27080590182018c043820f0196100c23b837d1652016c05a80db17f1032e00283530a9a14fc221849307ae4a6c05840b595f2132457f4087a4922bbc06d8ba280b7016c291406395d2036c5a440598a7e1534002835301a6010c02ac0230162128c1eb40158086000406980050b6e16e40b48063000205a459c81050196000459c80430076034c0608aeb01b202245ad8245010e2d5ca39801500a62f0c1cb9217090e2d7200ac00500022d941a38b7100aa016401c8b59155e06fc00a86310d1e1a3494380b503c905a60008043039e05a45b341cf8002034c06d80e715d62d6c3208a3482d30f3c5b540cb8002010c011924516d5018e5b380db01ce2bac5ad808d0a6a03041228b5902362d5c1ab8b7100c60b3c5b040c18076138c27090ec80af16dc00283530899010e021800100ae030426384b916d50306070800116ce132460140578b5616dc23b80430002))) (q (q (ReplayFast.packedGroup 6 0x11aa573c04716552b0e1f48eae8f531eb43d187b30f3e1a1c3d4468b81c62c32116c587045913a65738b0c803b2b0c00e44e589ca2c442748d7f01c606dc33c86610d061a2c678927719dd1a2e3458d6689d32d8c07181b70cf219848b08cfd1a7213a469a4b6396b233ec6978d291a5603942744b59a2c2040432f91ed0cce03943918e8d08be3a4a588c14116212d5e69693a91b692d261c18688968f0d4c002824f04aa090427892970aa92b3e2f9861d05d616f2561cac31c4e35cc6898acf1c612cf630d9164958716345614ae781ce2b9a008c29500212cee2c68eaa963f2cec58f4ac395860e0c7154b3b87120e447444b379a4e163469d4b339bf616347054b2d85360cac05a80809657012c0248d7a964f0e449694b2380a2080c0404a7b9a7607f468d463f81c20354670401d9a1637cc70181f90039146e7118a7b0a3618fa529c141027635ba28dca531c15145628d85150a162a623fbc04d0fed2c7e74a838d1d092c7658e8f23070e3c3258ec39107063c5258dc209041e0b2a58ccb1901ba03946354b1998aa03846ff4b15962a2c6407080db183d2c6662e80d519612c5606e80e501ae308a589c62d0c3a06a2417c6cd089e046c417401d9bfe380c6b6839100392c4609e8cf2961f0cac0d64b0da26a32bc65e4b0b834e2b940d54b098412083c16344a99c0634c466084a91b6d2c1e9bb8b05062e23ba582c5590b7e3e82581ccc31c0a34cc2548db895ef084c2924af59d460cec7064aef8b7e1e72574c1d30d992b9e06c8cb0872b014c1ca808095cb17cc09b861d02292b8e2c68d5095b305649544ad781c6039c7184ad5808a3292091c1411efa048a567c38700390d3e8528375069e113a566d24701991b1e02386c6959735846838cf709d23532325c1a10c952b260a681369587345c00e8d76957f1c8c88a91608d83277c16b8a9480fb0f9496a86c100f92ace15c85bc94f701240228cac94d329a40ff81f71cb529a672881f91cf1294e0fc8df480ab015444046a785ba062c35342d183c60b422f1c2d3027e178a51ac183030a30aa16ecc4905b927ae0be817b18790dae1f4836a93c3067488b497787060f8c1b5481587d22052494cf1f19360efc77f4841992a0efc77e483d93420f9c1f18cdc90770e2400441bf837e31ba018c347006120e608388d6906f0b5c46d4583854e160c41ad1b71101160e15385831106174c41888350e8e147c7cd887c906b20d415385bb094642cc43c856506be514a41ac2a710e2436c43f4833a05219fa417c359005d160e15387790b0621cc388858510fe21f4417885b0aee20ca417c5bf0b7216d48c4822510e2209c83a88790e9a1b3c2b545838b060a9c43e85751066216c19588448b070a9c2d7882f10b64a04439887d0b0620ce2ac887f052a17342df932f23824e1443c482f8b5e491c4174831862220c49e2456983c615a2418c2a7062220c42d78319248e220a418c311105f0a9c422482d8dbe37c2240c15501f21202415c225104f137c2b38554904b438c309481f885a1234226481d8216444a40cc04d0e5d205606a836a901f0e3c2914807812a026c144480587ca3d64946468f828a4082328c381068e0f94941836d0d1e1942294c30521521d1c29442e982ca0ba2401cd011b4a061c62547fb9c32351c0bd8dcc838f071c0f646058a7e18123fcc18102fa34423fbc0ed01011fce028820701011fc62bb85750ae225da17ac2f5055e05ca3f6c41f083a02023f4c5410a7a013402984068f9b12b425788968d331a6462d8e0f031a344234cc7cd03121a623f3c5af05e91f966dc8dd90b1a379a3f1c0c723ed1f862a1853d20111f7601c803700663192168c5d305a11f6e0b293088faf4a6c94e81788fa30a9c18492e08f9b209c69e47cb8bf61f1684793a68e0f16f4224835300091bf696f94508d3334440c58c328d2f0c642e98301054614ec37e87472321084e1068213058d157e2af844a801b036434c86970d0a408c383800d016d1f0e107820b04ad14a62ff85fd0a5216547ef47bf806a050407186348f6f121c9c447b1865243423d5c2ff20991e960d49145034d1e8610482c285c71694171479786261e5a3cec3ad23b641d23ccc1650f0d1e5e18093cc8f170c4c18087828f0f0c049ce8ffd00e61d4c2cc85fc8f07156414a904b0bfd1df62f693728eef38a40bf8ec886a31b341a84775806600e463847638ac21d8a3b7c4ab1fbd1dae07a84228e8b0c0418a8f990eb21aa431b85fd0b361d123b4c40b0d391c5618987148ecb06e40dd80808ec700cc01c91068e8317fc7c091d08e73159c114830726de076c7a2926c8dab17541b4857b09560ebc21386d507d5005e00b8bb28e5f005c7874725802e3fea093c017024d1c4600b92ea8e1f005c9784487802e121a386c017215d1c2600b906c8dd7005c38846e1802e3f2236fc0171f651b3600b8fca8d93005c7d6402f802e00ba040c01701011b1e09f8be48d8b31b474883bf1d0d0c8e19193b289d716dc27580048d7350d485946b18be64fca357c01707463ffa34ec5610fa1077e02581de8d1b12ac52942e98ba20ba2344c03720291a1e2e091c68cff173416946738bda4b9a320c5c30c8112a60bd84a88b3b157498d45698b7e27aa03ec38100f908c61538230818b0ee4062403f873200fa219c4330b39) (ReplayFast.packedGroup 6 0x10e415b837b05820c1c09284c90be602640ba8179013602548f3825b035a14fc30e85bc813310e415b8445217a1474262838105821f741838125057a13242498495049608e404c84e30a8a16ac5e98609162a05e432581e90106486482180ab026a2dfc5c88b7b0d1104d628e8c11241206cc31a9023181e4a3c57d40ab800a2abc5758b6716ca194456340998be616f430d861d0906155497a8b2d02e10076249801d01560ac457b82b1060e090412484eb092617cc09a8b3d013104d6872849309d61324262849508fe10142278acd086208545858135163e1a2c58387a9127a3c741778b2b015a02bc4178f5d26450bbe5d191251eb908560479292815700741278255049213ac2648493098a12542f98215058e0d3c58685af0556147456681370aca0d6c91c870f01564a4404787f30a4a161c30f8b0b03e60eec34584e5160e0ce43fd4215803a093c12484eb0992124c26284950be611fc87282c70b5e0aa420c82ab022e2b3404c81371616161c30f86c303e212a43d48215128202040578b2b0672381a04cc24107aa2d1a00ec099262a026427584c90926131424a82fd0be6179423590e5060e0aec158834f17420bbc8b291251eba0bc41b0802b0526120c00e8ae707422c1a178c56d07b50bbe249834f21ca1324262849508fe113c21882ef05e20d0c8928f5d026e2b9c1d0c46b0742179c82b8d5c87432ccc0a08ae286870f649a486c511222234443888b0d0e2212178c44f21ca0d3c1c0840507b200dc235847f02ea4a4c56c92470106025486982d915ce07cc1a183a11e3a0bc42f3c1231ab90e862c68ae3052a337c8b887be85df113c2188493069e439424a82ef003b44947ae81371bd20072177c44f07b2286c202834f02ea4a4c56c9247012a50fc71c82ef061e16341a083a1153625d22f2c099092a48ca1a1ca1b0fe217944e0834300e301c42c945e594361fc42c887290e6218dc31d8b37067916562f285950bcd2cde2ff8ce71cde09ac5ac43439382145417888c1118a21fc7bb886a85e3356c0d9863520464a3c650818718490bbe1ec8a1b1c7227041a1940b0d6d026627584930be60bc430e809904a20bba583d34916ad0eee26484c51c5a2cac70042ef8a3a2c642928567217601a412d835b22ca08ac387425189263e1a04ccb0705e2187430f84eb0992124c26284950be60bbc11e82510aaa0ad40ea842f086e0f641dd809901fa4a6a177c4c509922c1c23582f105de43945bc8b1f127a2cda5bcc2c7055212542758ae509260dec26284c908d60cac0f88a6915ce00745888b33166f3c7459b93d31b7d2cce01b846b171e19ec0db934920ae2b8a00ec46b1c5a007471c858d26912c1e178861f05de13ac2648493092a17cc23f8243049608e42aa84eb21ca0b1c57282ab0552106494b86df009a069c5bc42f189260bc428e8b190a4a3e1c2b390bb00d2096c1ad822b0e1e0b1a178c2f1048613242628b3285e30bc416385af0c1214f481e42f185de132424984c5092a0bf4147933926de0b1c2d782ab026e18240d48587172e1b0c5838ee885df132424984c505de09442b3824b0ada0bc417682c705260d8420c42f18a3a2cca177c4eb0992124c24a82ef083210145d98b7d16320bc25d9c5f30c3e0bb416382b525ea4a4a5bec2ef098a10642648b7c85df13ac2648493092a17cc21b82ef22be1474a2282f10c3e2bdc97a870f00d23cea178c0791f0e096c04d822505e203340ba8acfa55206b2177c43709d617cc177861f0c3a2b3c9c642ef89d6132424984c5092a17cc5d9822905de459430d855525522ccc99c8b2d127a3af25dbc93d1c712cb60d6911b01da2cb25bacb751c0d2ece954829302ea50fc99f870f16fb0b1c1218b3396fa2ccc19c8e7696672ccc7034b99a5e60d2c5cc4ba5a88a00ba5d1c587050d2e862a093b6973310bc227435186a200ba5c9ccaf1726163471c91ed1ab92e4e6578d2d23da38025acc9a512f6265c4c18687133d2cee0a692a8953738bc65883e91c4d27064e0936115350026262846b14d206a458f8009167624f478e4b3b972616342084b1f96ea38b258cc3a71fc529ee01a8039006630d2289cd3116b23602235cb1914f50e06289846b1e160e0477c4ad5827a3622025c04b15a9294e5298d0c8d87069c49e4009963e002473a467986723a9a208cb3b107631d2054cdd72442323a004cb9316320022003c0e50a3a06dc33c867b203a001c2898389082202a464540078c8601240238007187e1b0c6bc4b9781da1fdc14d80c9019e009c04c8b9586f247125c9cb9316f50026739800918d12e4e09e8d7f0b1a362258cc0e3163129ee58c80e701be317233ecb11036e19e43308f5f1b3219f48b08a7a971f14542898642806f00d401b803318592e2617985bc970b0ffc1cc8682970702542014b7d92823a02583c7f1160d2506774858d1dc124f65be89410a0e24f254ccecf066e3b8a235c38308d5144e28985190a122a625c0c2cf1cb12df628892b296f704f46c24b7980d21ea42929072959b03a40468acd22a12cee59d8e7296eb38042c68e3896c703a40469151019a2c4c9234b2b852a238c20588e0961b42ec28e44e589ca1472341c58508060ffc1db83788cfb347457381df036e3c7433c867b22da1a0c7788e692602391a0efc0e5036e19ec33e864303be)) (q (ReplayFast.packedGroup 6 0x20494d802d20aa187499f40318c56124c26284c9004a054c3de8445003a00c40798b23006e2d8c00e8025088a054c26484c50062124c0798b23006e1ef423f81a7048e1324262802502a61ef42498fc1003a111401880f3164600dc0d38bb7048a0e84315828f08fe24f493387a90102121c14d87f1012e251c04d80ad143608fa04dc4c5088a17cc05881df0a920ecc04d861d021a016c154802e813746ac30440978eee374a01bc23b01e6042c047915705ea4c8c0ef86df02e605e4194852c80630e842498fc10c561314264828f004a10e40a987bd088a007423f83d9143600c402680b3172e03b493887f7012e121c573829b04121fc4066911b0fba097c0118083012a0c3c29f809b006e0eec2c185910e521c9c3499123236a43ec5ac4037846e27041828e13036a06cc7668b8f0c9a00dc63e40318742124c7e084c50992009421c81530f7a111400e847f006207440d38343048d07460a9849316462b9c26484c50c5611141ec8a1b1f8211fc08581d10776094c0b9801f2536121c0ba82090461094e0ad828f161e446c19487f104a5074658a8381046e27041828e13068606cc587911b06520a7c104817901060742018c62b07b2286c14787bd00ee019414e87f10062069c1a183bb0b221cac4278851109621247c89040868724f411b40318c5617cc085888b0c3e18741a18175216e48cc2a692190d92020c01883bb18210d0e445815b07b2286c14785f3065248cc0f78ae702f2020c04e80310776094e3c3823f8b221cac367859480630e0401882378ca238e2018cb15138214541828e130366074411b8005176a2f140188ad083a314543ee8b8f1d9a195c326803718f630846208c7f08be201201bc0a7077e3b12012c253092600dc2b3801d09de0d7c01292a703b6095a012c0370926159c277835f04a6007401281d100f22c64058809104b107468728036804b13ac24a802509922c2c86a849304a60d3c262801d105e095c58c823f03a1094e24980371f0e439211fc8510a0e21520efd2dd016100de01b847b03be009431584c9098a125400e847f047e0d0c129447b89d617cc9538acd2462186c20283c921ed0d0e11f83bb0a3a04dc07f84a915ae38e45c991ed1aa508fe28e93490bca16344e0830508f634fc0bd8dc483bf00dc012862b099211fc0ef823f16c6094e0d3824790a2213c42588490d0e215211fc03709261254079801d009e2c6c04041df806e124c7e080250c56132424a84eb003a0b2c0ef8b630d85077e079804f01020a6c9188343048d0746235882f1c722b2c28991ed067604046c74037898a007401b84c908d620bc1dd851d0bce38e201bc4c9003a20bc1dd851d0742124c262849503a201345cb80ed24e21fdc04b848703e60a6c10491e3019a00dc013802306c204dc88d8e390aca2b9c33e81df01ba323a0e8c4c9098a009428e801d105e0eec71c8b15074207442648025092a08fc123c1ab027108fe275834283a3048c5654025892a0074264802505ea4aa4123808f092613ac2f9823f015e094c8b483c9080a00b403481d102321b7a165ce391daa06246ae4253899217cc6f890f702ea05e4a2c93e6847f007424a84c9004a0bd42f991570596023c275823f04a62e642aa42cba24a0b2a23dcdfd0b1a384217ac08f0a96186c30f8acd255206b417a8174848f0094275801d0be603cc122823b22ae091c1ea87be848f03cc04784c9092a17cc30d85870c3e04640b9813727cd0096262801d048e125495484c904ae2c640ed841105e220bc1dd80248823150486c402592ea124c24a8025082228541498fb104520ca43f3847a942b025402686cd10511046235882f1e3a095c07e8a15004e4a6c1b08410942b25d4235825701fa3c7450a83611f6206b41949297017d28564178405005a10460f9820b0aca1042016c081253a415423d8178804b00b40128029262e0d840bc840508f525d629e93f892831b345d2424789263e1c87282468f0f236443588bb0f0e21fa460ce5f11b120be41793750316062461c482f9a2a470c62f4247898a125400e882f048e0824460934105b20b1486282ab02f123062498495105e08243fb824709d617cc4608237252e10142f992f520d2500423d81729183132424a861f2552222e0d690b102e920be24984c9098a125400e937f05e24aa43df8361017e3ec47e8832922351efe20c82c88e630ca40d646799c2a345c0c68c608ca33b540c58c988c9714442838a148bcb38e46f0817b1ab915965888a5289cb17cc0a6918c87b7345c63081811b550eee460920687430e641bd423d847a43021adc18118b90076315801c8687053457240c18b0e501a05fc2f101330a4c1b0401d892a132400e8439088a0264124824f21760af409282b7060e147405580bf018204dc0d3893d177d02fe2f985bd0c3a120c5b186c30472147470540ab824a4e4a04cc01d088a10e426484c5057a049415b82c1217a026405580bf0a3a17cc2de861d09062c4c09a82ef927a05c2068c22501a108e628e86c302e319e473c41358a3a2dd2055c01d013210e415b8445217a1474262849306f60e0416087dd024a0af426484950136138c2a285ab0c1204dc0f4904316d614746089219002a48240d9863516622d345cf8667020a04aa04dc51d0be616f42418b13172e1b0c75e40998926) (ReplayFast.packedGroup 6 0x53409b81a50fda00ac20383610a82076427842979ec616bc2d6855f15ee069c02684950e5e2c2415a90e51d360eec14b8de71c7e4f4c6b2435ba53e134c0c3c4c7033a2e1204cc55f01322cec9f3835b035902661cf81aa803b106425c80070132007485e864f0fee1064003801d01322cec25c90bd0a3a0e848bc86dd04863d6c88d87bd09722c5428e86dd14f6125491985650a36061c3ee46dd8dba114220cc0070132106420286230a7a152c30d825b05763afa3fbc099003a1fdc25c8007217a1934327c51d07763c0c7918e3f193e35943278f2c8c9b368c4f5864d1a11186e584861a8fef001c00e809909d610142728437834e124c1cfc4d3017f03bc2114099803a110405f8b3b073e0d7c21180ef00f21cc4872809886bf001c26940bf8882007405f435b81de134a05fc007073e134c21180ef00f20d7c872802b06c10076003801d097a10143128197000e007425e84050c4615242a58625033645e44f08419098e0e84227809f08621b5449487dd107a0d6c442401d898e055c00383a122f211fc220839f086e06ec00e819d019a189401385af10522bdc872401d860e00740cb86250c4e16bc2a48af721ca02fa00ec5f30fee3e1c57b85af003a188a3fbc35321ca0d8401581370c071f7441e835b1142226c2e686028fcf0ca49f086270b5e43fa3eecb1d1b2e32446aa8f0d1e42205467041878fba061c63b47dd9a4234945a48d4e8f7f15642ad88928f7b068c84147a9897a131c8bb47878316062461e451b962a318c28d901d1c6638949418cb2870f0e341c38ef487d30fa466f40d181a205f40bd8c2e86b7378c6af818119350b2e1ad8d030596369a1adc35b059605f461b435b86b6344a3bbd04522451d0e38782c88dbb0bd40c384628dab0e9c292851d163201a410381c912811b0e9f182dc8d4f061c6374693a0e6091a345d0730a291a1e0bd81891b9519f62b8857711d519e60c08183190519462b6825c8c9b061c629461b848645cc16344e98d1613a2279c24509e5179e13b8f568bcb2bd473d41cb839638ea2c8ce3b1dae05fc6f1452d9bc205f464c4515927a3caa289c44306410bd66378c9f0b1a324204bcda3127a025c17a8d0888c734cc6b2858d1aa90b7642482dd109a212c36a885086433c7c74d858d1e5504d609a8320856b357c71d817b1bc5033e0678463056a3a02254cd3302f636e223dcd51191a06046ea44519ed238121ebd31720aa05cc3708b82819316142f99125170a1d0c0648541004e26c21dcc2b70b790e6e0d086dc804b24f4012436796323d0a1afcac9034d0d3e2b88575113905c60b881cb839631f40be8dc6839705fc0e5434582f206a204dc09b0cf10d0e04b8d0705eb061c62842ef90ae2154945884485bb21242058846859705ec0c38c4c857314fc2a683d6856b09ac7294267830636a2129d1e90351012e023804a83a30ce475241b38496386a09ad0571a0a05f461c40078976001a086cb4515f903b635382dd146a311467c40d1988e061c67e40a985fe0c14482409ba6b632040c38d42812f05ec0be8c3a803b14f42a58545056a096a004d04f158e503c560817b1589001e00e84c509260344222800707e60742003c135003a034422284950f7a18ac24984c5099217cc341823f04a6043428e91c506f20d14004861d012e026c3fb837f01da48cc59187dd03e606cc1dd8e3915aa001c05441b38a3a08dc4e083050366384a004c0d1003a13142498495026a1a0c08691c506f2111411f851d0f7a1324858829303522e5c12b8f61057e002209ac49501a21ef4222801d0c56124c26284c90b0a17cc341823f04a6097c30e8135024a0c1c1258b9728022c4a12fc2b700b5094e270854d172904d615e830705822e848e28379052604d40d4851d05dd034600e84c50b0a0344118c3b120f6448496e40d181a2007424984c503a34a9c34140d1803a03442b6937881a3124c2628495003a0744068810d238a08c411cd121080908c624a8493021a4714118823904ae0e6c8af823f8ace13ba11cc2110fed08c608691c50be608e40438230847344848f7410d87f2043420840d1803a124c26280d1080a44848e292972672076c5d040d1803a124c26285f301a247148908231883241ba068c1d1009a124c24a801d04622e843fb820f01a108c61dc84eb0be62ba415a41d1803a124c26286828397062c62741b39d9a31f46e38b271b1905c67098c5f030a36a2086d1c507fe4dfc10487f681a31c4416340cf84ce118a060c2c104b5025e12b80fd013500c60478450805b14fc2a7825e804b0b2c123401d804a111400e856723de47948ba401d899200c400e802522ce10e40a987bd088a17cc28e802d012e2d8c12b80fd013618745898f6101a20304067912500130d0c00440fd8a7e153c12e409b8572016a04bc09517a600dc11486290c3a42da016c51d0992124c2628031004a054c3de801d0be611fc01681a7127a091c60880970c3a016c1598ebc812f1324262802502a61ef428e801d0062124c01681a7176e24f454c8445013611fc3d483a122ce025c4a380fd010204340568a1b02e21edc2ca87f116562eaa086c1df03aa45a207ed1250471026e28e825707b20d0c0e5884710a2213c1b38854805b042c016808f015608a4314832902e500de0858178805b095c4ba80fd03aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x962218445024a0b0485e825b17421474115822707ba0d44035806508460c8200ec3e91e0d0046003801d004a004494f90d5034a0a5a008c025003a053400881370046012c07984a30161012e0128419000e004400e806f0096009425c8063246213a41cd87e508c64f4c228406f897a0092031d17921a900960088025003a09240a68137048a04b2025d07721aa2cec9fb4025803a012c0088025079a101427584e48097009400383670641009600e8011000e00941d1876b1ec6120c9678404804b001c269801d002203c40a6921d026d00760128063003a001c025929f09720762025c011003a018c01284b9000e048c1d0847f00de09341248606804b004403180f3003a001c0128f6302b2004403180f30be6001c0128f630b56161424440258022018c025801d000e11fc08d836709a60f3412484f30049046e00380630096046a0acc159079a10120acc23924a5018e00e8011000e17cc03181591ec616ac8c5829682b3004403184b9003a454400383a108fe1294037c03f073d018e0038207074601bc11c806280df001c008804b00de00742f98207074605647b185850b56462c4a6873f0161056610383a3000e0044025806f003a4544211836702b1081e025835e82d712a4702404b802203c40ab801d037900fe41e89f3134100760038011009600fc00e91790946134c20d83cd2462113c10a81a682b30f340ac403fa2f20ca401f873082b3357c7958e3b1d3633a46cd8f291e220e1c071836a809712f4025410f898e0c82064c0db01ce330a025c007003a00448bc84c706ce03c4190829f04922c6a00ec011254e032422084b9003a001c8bc80110e62069c5c2808f22ae0e8403b80d301e601e489291ef009607bc2318565070229a40bc803504c1032600892a7000e004400e806f22ae069a037c0f509a50076008800700de12f400e406fa2f2067401fd29f2461007600880f102ae001c00e84931f0e2c643f991571d3600ae7388de319d205ac726401d800e131c008849324720c843758ebe8023004486a8011029a001c09b8023007e45e400e8367077a41cc01584a309a6106c21080cd00dd00ae0cd87a90c4d004600e84a30192004400e80070056048c94f841b03b100ae00e800706ce41cc015801108fe4f8c9c1824681930074251847f000e00741b3801100560564269841b0d2500ae0088157268a00740038367098e00aa04ac4a309a50046064800722f200741b383bd00224424919856d20e6128c2b293790742446c9f1806f07760dfc71f8c9f021e379a037d3e3077633b48d98c9f00de3c52008c20700220324003801d06ce128c8bc84d308361084066809520e60eec71f8d9f193e4c4c6f342078192001c00e836702b100460648007003a0d9c0ac907307763a7c6768011193d056636e84b927c50326263800722f200741b384bd22ee188c2d781bb06422c2414f40978846134a00ec007003a032404b8159253e16147b185af0b5608240ec83a30972101424a9121040d08261bf827706660cb4125910e840f4c442c284070a824a5c27882090fda4ce4417877283b32e1413b916b22122e5a091c5e720ee3d5a04bc0070192124c7c383570882056400e847f024605d48f7809682470d5c0ac80070192124c7c384950882007423f91ef012e42c417982ed0245025e04b82dc8237134c24992ee8193007486a80c90972056400e800706b6046c20f847f040e07648484207856a081c8db82ee840f3efc235411b81920e8c1ad8585000e1cfc7b185ad0b5e4a7c25c8159003a101424a9121080e4bec94b851b0a4a4c5410386d51746046c19682ed0bc9146e2c284070a824bec94f84f11ec22e8c196846b20aa0bb43f692750bc911ae15a8703052a3a6a1adc0c909720d5e0ac801d000e11fc36141d99f7e05d2064c3570832001c0ac835b1ec616ac00e929f03b205d48618fbf019217921adc3570832001c00e815906b607640ba8fbf21050d6e1ab835b08330e9c28e8441047d0e7e491892113da24721adc00702b21b745c2801d08fe0b721abc00702b2134a17ac0df01c23a5a0acc4bd098e055c00e8007037a4d1404dc079064100ae25e8320803b00ac252801d02b200ac25c801d097a110400391ef0c9e026c4e0830501330d5c70b402b803a00ac17a80070132068c3d8835b1ec62e142d7840505260e8c879836086b7001c1af83a308464bbc89285e4813345e4312929f0b5a026217ac007005600743d89179098e065c31286270b5a10142af81bb05260d8417a8f8716324be217ac53d064243c4278402b803a00ac0acc3a71f0e2c6412b402b803a001c0158f630b5e048c0ac82c480570074003802b09a6124c21192ef224a03bc57a8b0282470b1484682c88057131c00391790742007423f802b13c2066c19080f7053e08248c2801b0c4610141a986028057131c0ab801d000e189431391dd0b5a14f42a5855f037602048b78320803b001c00e8f630b5e048c015429789722e12091c3a715ed00ae00e802b000e4a7c0c38f630b5e186c25c846b08c61b74091845083b30bd423187e508a20504910402b800e00747b185ad080a157c890802b23fa07647c38b1917410766003801d1ec61014890802b23fa16b42af90e5252d00ae003801d06b63d8c20291210b5a157c94f81870b5e161457b8297009e) (ReplayFast.packedGroup 6 0x186631c87512215179e2e1904121f61c4a272c4e50bce27545338a79060629cc36e8f532745179e3258a65200a28ec2bf89d3063e174c2f386188c97192c53089cf146e0c0c18e464b8ab2192c4e58fb91375192e181864b063a041c531464b860628c418f85d302ca1bfa272c4e50c96296c4fe8a970abf157c30d464b82ba192c4e489f70ab21d044ef464b82ba1c2c3868a910a6212ac2df864a8e1b15643a086c08e170b5c52c44e589ca1c2c4e389f513f212c4a0187591f6a47444ee470b85fe401489b9395020e2a4a383c4ff21ca2a8236ad41d14ad139627286d50ab215cca118c871ef626f236ac9c313b20c1436a44e5862a0c0c2e890eb09ca29042bf874489cb13947cd46ff8ab215cc7cd90a70eb2166c902461b8956186a37bcf9b0eb218dc8d446eb89fe47ba36ec74708b51b562e8857f0edd1b0e87086a78b364cf2349c29506791a2e17f864f85461c52325caa50c950b8e171939688ab0c4429582a32516115433f464b82ca4c1c325459f8bb2078c18b859e8c9717ec3a386f502ca127424d85390b4a515a320c3130f05189e385936e8c4b0ebc7c691d08173036c05c46219da6364422c8ed88c3705949b64603884e50822f3cf3f274511ae2d5846a8bbf07747c745b58a0e2c12277c55d0b86429a068c0d109dd159621380408abf1bfc7fe93a28a9716fc2ef910a8a8716fc213879c8a37109c32045159a8a385c0bd8dca8a27031c2c480ab21f113ce40187f918b605ec61944f18552074c16344ef9a1a315c0c08da08833106476b44eb9c2e1a1c6a284e988863b5a0d5cacf0355120e2dd848289cb15647bf44a988b2115c6b84489862e0c4446f44838e1a0bea23dc0fd1566095a235c5b90b6e1c1a077c08701de0e5208fc143023d118e36690c9005d11460808f46889f14448cd44379e4a366c22e8f10884316b422444199c7606246af4405975222ba1f8c58910550fa607a915687bb141c18643d5936e041c515436b91020dac46c42878a860a1a1cfc39f12a50f36113802e876b3d14463439f820e24121c3c3870a610e6e29882d713ed0e1e41c887c8703379464e81811ac50dfe6a38dcd030232121b5c10711b90d9e18d8f2f27d9074670481d11ced0d7e5499429152d0d6e55e82d713f90026010801f02e600243b94357809a014c1ff43338652468a191c9d9209a26220d6c1ad05da069a190c31305c10c767db85fd0e8e1bd428f872c85df00141a9924116e22ffc5708b5325a62cd2166c21b059909b61368a50852724f46cf8e3f0526379a038c55900e10996732826504d232ea0dfc1bf1a650b7604480a4856b1a9c699429d8dee254a14bc10524350a4e8a58cec84cf16fc7d140e181c220ea052c0e5014909862f693d0813b02740bc425f8602477a128c04d0e49000e09f80028497013c8de42478ae22a3208dcb1702362db211cc0e301ca3a4210ac47b07ce0092104c29306ed081e131832e83d707ac73d415982b22e84a1b41c98aa6072437041d98b6a16e412f41d78646075c18e89fa83af0c8c4d341cb83961f3444c84b1114d072e45988bf09562292087c64b021d061e0c38a7683670d4c002828104fa0f520c3c187095e12b451c4187948612c453141599742096c2a583fc82a713842a68545136104b61f992a68097012c6ea41238a7a150c142411b82f62d3a077c1d7230902fe8f481a681570a7414d8080812f025c0558d1502fe3412055c0970312099a04bcd411c2605ec6e34079992e377c0be8e3680df2f240bf8b4e809736d42c68de0804b32846128181195100460779090800f00442218007004a4c5475f4025804a0044003844523de01ba012c097004a00442218445000e3d8c2d58585253e47a42f991790652012c12886bf22d6134c1f991ef01564a9c0d183f10366072c1dd8ec0809700442228079000e009494f8329012e004422184450b0a47a40a9804b0746106c05581a310324a9c05f410fa486286205fd1ef017e0af43e140bf817e38fc56a8c9f2442379a05fd35f077502ae39f809b806e069a04bc0250022001c94f8153098e061c8a18b8480df110c28a4025800e0044221802502a6018e9198ebe804b0094008800706ce110c04b868a804b001c0088443004a018c037832107461daa04bc0250022001c8bc923123d2018c0d387310155018e008844500c601e61d3823f0a39018e263804b8022001c289402580220094221800700960d9c345404b8022110c003804b00c601be1d38079012d018e0038011088600942228321074608fc28a404b802200942218153000e131c04d81bc804b00942b680070022110c02583a30846449475f404b800e009429e86270096065c008844309a5012e012856d0022110c00391e9086e001c01284c70022110c19085670a390096008810f0a8a001c21c85f300c6012c3108197004a16f415985e4809700442218445000e47a48bc806f035a012c2694063821e151400884390be6018c31080bf056616f2031c01108861114003806323d245e40d7804b0641043e00391790022110c22286230b5e02fc892917321a6049415f807f00d2043c1ee855303921b7a087c0110886001c0378096817f009400385e500df001c008844500c6110c0874063874e13bc28e40258022001c1d08024809703bc02580cd076a0f72025c3a3017d)) (q (ReplayFast.packedGroup 6 0x12b418694410eb23ed480d89b71faa279c0e789f4806f0fb40bb8079006d01060b2804080f345e49a980c700f2107c20e84c5099612fc05f4079a48e16b4063917907fe2e148909487013900de01483ed02ee1614118831105fe11840038037037601e420e84cb09824a7c7b1819d0b5a45ec39f844901624484537840725f64a5c76b82c12672096a03cc2310b0a0d5c03c819d254e4a7c94084c30b5e16b48bd844922420ff476185530a820b0406081251eb6072203cc3570b0a100c0f783fe806f00a41f6817704620c44230800705fe00dc26a84d1253e107403c92a703461934223809b0187385c641817d1b95026e15e90bd0a3a0a2476040798b0a1cfc7b185ad0b5e01e48f4809a80f316142268af722424394390403782ee00a41f682310622118400382ff02b2107c20e84bf017e030c9538079006e068c0b84079a54e0fd406185f3000e11ac204823d0c3a068c0d28079026a0adc21f90bd0a3a0a2450d852d068238d42548982847b416c8f48125068902fe2c2873f016202fc94981790216112a0acc17700520fb4118831108c2001c17f85f309fa030c95384cf02b200dc30e81a301da111c21e92a701da11ec85e923b04220a246e48e1502fa320201bce0f18f21a640be80371b85056695380c306ae17cc129861d047a15341fc87110b7a1b3421e81d302b108f61ab85850be64714890913f0d9208f41db843d07710ede22685bb0d9a0b1c869932284a7161494085af0b5a094c890844707fa05641db84ec82b3056435f82c689db076c276828918b1094e89f844d02f2094a27ec3570b0a100c1ff8b8503df1a0c890807f03de44fc99186e088c329c45478461144d02fe05f813482ef00a40bb44f18a0e267a144c9c126c505de1ad828905fe0594083817685cb47a48c685ad08990a468f4844c813b031c1ab873d0db60ffc14891210b5a11348f481a702160272020c31100810a462c480c70e7a2adc2a8938d0aa2031c0d391e9022a1b84a0484f082ef05dc53a42899526041c54b402987da0b94118802884074cf4186402989fa1614148832b248e45e406385c5061a0c1401485bf0406273c4d989d920ea109c3a6879d0d9e056c9ea8fd7035e11fc26191e922f5080e27c91d908b500a618680c70bd214c44e889b513b6156422d8427075a1d1c97186f5042e4d64144930d02b6080c0f68fd7035e00a40dc8136852313f41f083050af616fc2be89630faa1f4c4d989d9062e3cc41d6874f0e9a1d1c3a986d30d9e1bd431d93d5067a0cfc1489147276a273c0be84128afb16fc30d944e8af70c1429889b512ca142c88144fd860608c42bd832b248e171427e857d0b7e162c881874f0e8e1c5c7a985d509f24e8c530458b94060a8c188816505bd15f629885590b1513f692385c506561154181853108b61d3c3a387170dea3d4c2be860310422a1c9cd857102b613f40dc8fd68afb4e8c50842318b0a106c25182308af70c0c2ef857d0b7e15eca2787471ea6193c9d1897c8afb15f429845df88aa0c0c298845b0e8e3d4c9d1904d13151596188846182ca15920bbc31f02ed0b961f685df05ca29cc4fb8303054617641888a9102ca109c3a580410b8628a47ea8aa285cb177c172815d08b61d3436789fb0b7e15ac8d7938513d1103618b869285cb177c0ae83ed0ab20b942308a6685cb0b949a9840d22061d1c7a982d727462a52206c40d14250b96172840d131d177e2cf8697139e0c644ec8465860a12b4232459f8ab2509229dc59f0a761d1a2cfc559232d14a62e884ad084e14a2166c4d90599025620d809489f315c428393af09f207741b181f489fb031c2898225083a4c341ff81dd09f90b96181821b06260b943208a9085cb0c0c213816500e60b92272c36909b2109c801868d0c4a1bec05982170e2e177c1464315a7de0c5403987371f020b8a250c3050639119631e8748881f1ab419043ed89ca103c2f389d3138e27d44ee8575084e12ac1d7859f12ce0cac92385c5061a27e41b4869b0e261c647da86d90dd212841f6846502b602cc09481ae8b3f27d44fc830d0d4e167a2f3c5e714aa29c42af8a8e8bcf192c19585870bce29d45328a6d06224e8c17f86ad1ea61c5c35a82251fea4eba2f3c6dd0ce60bfc373869b0e261c6c35486a50c760a8c18885e68dcf157c54446dd94ae2914213816506220bfc020864714023d145264673907e2a4c05b8ab08c97192c34589828c971a2c4c6897b0f9202dc4cf45e7a1ae19fc19f815b02524fd2207c40f0bce273c4e885bf2822186e3a686cf0c334e9c18645e78bce298429881650b7e0c4415182de8bcf1564181858b0b7e49fc3a687470d9e3d4c9d385d5a746297a2c5c46114c515f61818641130115ee530879912fd11869d18ff7218d103e207846113b214c44e191d1060a1862230c559060a0c3423083690e82276c283912a8a170c5c14a904a83c747440f1857c88c315644e285bf0f95103e207853108ab172c2df90fb251614ac15183110d3e4e02207c303081e16fca27874d20521152207c5590606103c3a08a870bce29fc22d874f0e2e4e14399440f8606290c206c42702ca098603993a2844316fc3e2944e816f0da42bd85d509b2109c25583af0c361bec37c86d70e2e1b9c1f683eb081e1ccc23084650b16103428593030ce6098432b8221016d) (ReplayFast.packedGroup 6 0x48241774151808a015c8fd8151002e051c046837d049748cc12540c1815203020a8c05723f601142a784df0a7e138c00a84a90a3a05447b981f90d3512a6022805706fb153c29f864b04b1030642b83011089011626f868300ae0df400b82bd01060b042548bd3162a030428e91e908a60114a399042808b19042f3804515e1179e3268005007218d432290230c6512a632080170b5615142a6854f09be027c060851d0a6a07e425490e7034a1824553831916862d849e48ad2895300142f38bf901c22b6a1bec4d50b6e16ac23b862700ae1a0c32684df09c6138431e810b17a60af401786db01060df459480c10a3a51cc5ae81f9095103062a7853f018118f617e863d04860af426f851d28e607e4177828f0b56151434c862d0512442c3048753061e412231ec6270c9a001415e864f0c7a2dc45ff8b53283e2b8231ed2090bce18f459f800b28e22c82327c5b70b5611dc3138015000a00e427082c12582193c90c8b290c6a19143338b69165e0a5c5a5468389aa015c8fd8249057a1904127864f0d4a005c0468017010604240a386830c9a001401c85ab09c6439c3168137248e114c0f88aed095219145b446a5849e0af432786830d37128c2db85ab08ee189c32680050072138495386db034e0df490c8b290c8a24640518af88d33137c28e86410c9a001401c801528e60124821901105de179c9044693857a2f020fccbbf03f22e2a346c1cb18310cee5d68b7306762f3a343c8c7060221e2341c00116ce039c5ad4673970e1a245cd464f973a07ec5bb462797ce189a320c64117711936002838907162fe2325c2bf233119060a28b5c8c7b2dbc5a8817d15bd12a657680050072000425486450cae18ce6048bf9251e2be2313cb69027e2c82024c049008e2c9221ecb41087a2b1c0c28b3880df01bc5b6462580d6307210ecc95043a356230dcdcf1c3a05f464445d1862227ea2bdc5d11b1508c664982311bb5145615e81d08527114c873918b052507662d781d8870717342e9895486db0e0c1b690ab082d0f6e28a857b07b6346230bce1d1a9605ec6e745bb8c2e240a061c5bb0185179e5b48b4b02fa2b6a149c2930bcd185e0b289388527147414945e78a62254408389008bbf1c2417d45d5891e11d22e8c2cf1cb916ee2dd94191b5916ee0bf818b18a516567698f471b21162e25193fe8afb122c26a44ef879e13ba2bdc687030636b2277c0990f0e318c0c68d1888c30e7440f43db82fe34221a1d1f708c109ae1a183da84ab095494884ef069a00ba132c2651d06395c1358cc280fb3a3c6618e8b00fa36e21e4c42d089209cc23a434b87920d2a2a0cb811b0d14b67508dbd030a31ca27ec3bf1bd5075e18c81d7062e0b5c4b444ef848209542aa44ed871e002a258c0db08d30f9c899425398fa094c6e344678dbe4b72230c22508fa096a001c04700050e462348466803b00741f183e719b50e361c884611e2e0e3477b44a98dde190c2428049008a32da1c8c38f072111f67b0828284f303cc13c935688d71294316439187120e4477d446587ce33620fec1fd199511861c583931df1112e1f380b8887b2d045af43f98a0e14444c843ed8eae278a1dcc42d24f64f5a1dbc19b068b176c7e94341852a01c2129c1811a8108f63f38028846306046ab421d8302377205fc3a1017d08668268ff7221505660148159065218ac94f41ef820e276201dc03b1349073e0e784af095a28da0e7ca41096229820e4c13505da416a0acc0292872021204dc507062e1b0a042c0290136021431690b10e724dbc1878325032e0724204841b02b2174c0e789a3134a46b44cb41cf8b024fb43ae86e3039e29c454787cf144d073e50d93d882b329e455d89a9157a2aa454b8a2f0bb2144404e40858c5a026c1f0802921620c1c9b7815b032e06840d181c908360fa41828ed91c2e36446688c83036a4ab404286570caa197476b866b0dde40743598159014e1884769921b0966017c2158aee839313542698159860e110c7a690c503aa45ca04dc0292872026a05fd00106f9026e01489d7017e026c014815914b62aec53c91d10df21b3c39c8aa90ad62af20acd417200a056451d89830636185c3ac8fb527624c220acd4170c4d02fe01489d7013618b401480bf02b1061e182910a82b300a40ac83af21620c1c39c936f061e056c0cb81c9102e204c4c28a6b060a135c2ae90510e9e1d343a385eb20521bd410e8219093e12742d28429085618cc33681870cfe486c70b41c989563e2a0acca3d060a42c4183873926de293c0d085c320a21d343678a5913e2188204dc0290136275c54b898d06362a3c39c8a810b4e2a4a04dc0290136275c4c7873915062a549978a90813700a4316809b060a42c41838739061e3b640ac84b10eb24e9452e409b860a42c439c830f064a026a0bbc51f1f2d05662bf8fa4817f0c1418e90b10e720c3c192846512e228cc2c085d309dd026e5188973147e16042ae85c30ba2429a03cc4ab08f900de84a93a6805346dc1f68029006e026c03c89f90b9a274c11889dd136e27d44b383dd013b156c14a8577084e0c5c9a791c10e561ca42cd90290d9e3ed4169859508b2406a04dc029006e0fb44fe809b26a626dc4e989dd084e12b480d86390ebe274c4ee84ad063244144fc409b805200dc1f6896713fa274c2e889dd084e))) (q (q (ReplayFast.packedGroup 6 0x28ac52b89a513f21eac85c88fe868f28bc510882512dd09e60f0827901fa0d1c21685db27b64f5c1b1836d0b7e50443a78717049a0dc41be438590e21e2c42e437da7ae0d8c2df94110e9e1c5c12693db0107020c186437190ca1c0c44e876911190db6000886b0f1642dc43f4347868e22ec12588b6868f0cec1a3836d110e1154438436d862a16fca08874f0e2e109c838836586961774186434b93da115c12643478b7e50443a686cf068e4e9c4464347865216fca0887470dea0eb418a841302b60a46241829103510cee2ac88af287221fc18091910f161d1c43586f51ea64e6c19591d102b63f5c4504337912a2a7c4434315849622aa0fcc8db03f212b44574279800215640f0827901fa17cc15c842d0bb64f6c82e86b11fa642dc15b82ef062a16fca08874f0da61b8c19d8337135a1e2c4b6433788160eac19b433b937a1e2c4b9431593161e2c4ed42798002078407e82790b7e50443a7874d0e2e40a415c842d0bb64f5c3588fd3216e0d8c1508129049a19fc188830c84f3000407e81e10ab209e486387470dea3d4c18a842d0bb642dc9d189b4862b056450491d113fd09e600080fd03c217cc2ac83ad057210b42ed905d0d623f4c85b82b704f21d3c3a386d30dc63d4c177831508160cde1b283c3051e028423d4315a7462712177c58525021c440d28402857350e4014427988b642cc18190bd13c907a61d685590bd250443ce85a10e9d07860f0894f03c2214c0f0893703c214c42df80fd1222158418285fb0e8e1bd412881e9125909461d684130c06056c9b7890083c30784070c85710aa16fca0880e10e9907e6448802d11b507860f0893b03c2245407e81f903d224c20fcc953084e172c0fc93590c06056c4828fd9013b23c414e809c83f31be436786fb0dc6172c213855b008215ac482894303f223c4375809c83f3161c87a83271fb216b4226894902164dac0b9828f100d00de01b824c83c3078449c85bf28221d3436793a7126907860f084d50c5a07a42df94110ea618ec3a386f50e9e1c5c0fc890b060a09440ad816511ea3f6420688e084a347444848413075247141b1824d121d07e62df94110ea618ec3a686cf0e9e1b4c128824b02ca056c0fc831711d63f6418641f9860a16fc8d7833d067e16340fc4251875a16fca0887470dea104c125892a849b172407d424b8b7e1f14a0841f982fa4ed20f0c55909aa18b44898305218e1d1c3a986f50c76078449781e98bb63f4c873905c83c30eb430184131206056c7ec840d11dd073e0e78a910d2e27620e7c305039e1a5c18c89b322063f1418641cf945227dc151816500820c442cc82de82a71a5c438404982ca01220a8c1e109f5043e45e88930f9e22c2086c8dd112a22cc45f90670b8642f446440fd8c5a135207dc5712809038699d8850813f000404f40a5a216244a051c9c5081626d204fc24d04f1020e3c5886680b3248c205891480af15cc2bf889e80930c0418a400980fe0022021c0d5008500e6049834a805b3e7443d8fdc802b17342f1400980d21eda002c3850d8d0006016800109920052000c0090002181400284c5005900160008009000a0d4c15c84df0a3a14fc3058bfb181e304401c83bf15ba4a9c57d86db07ce0124127907e8093137c5238a4b0a0e2922000c02d0002131400a403989be043c50b947714390006004802d09c22dac000803909a60124245896080930024607854d0a8a2fc41fe800917f60f8c60880490916001c3164049800a0d1c26f853106da140c52440398012137c1d38521177500b60048058802b304c004c009097a002400a84c3243e18940298051009e00b2004d1b7002a18940298051009e16ac2db88d3001212e425f802d9652217a004c545002a01342a68053080e16dc2d588d30c4a013c26f800909762ca4408880910161fd4281810c8013151400a804d0a9a014c20385b70b56234c31184d50886128c57f923901460024042877a802f03ec1d18486802b005401c84bf097200b42608049000a138c5b98c0d179e00041c581451782005c15f81e90ce5012600a84bf0d2600b201cc015005a12fc260833b097e1a4a016c0150972015a00ac015088600b400a84bb097a2aac23c402d802a110c0168039048a0dc201cc02d002a12ec25e833a805b005412484bb09be151428e8b550b5610d4553848b1832054c0e74017866e2f6a00ad1b7002a00b401c8057001e005c2a6854f013e01160cc90e6807300b400a84c30b5616dc23b8057029e1a4c01c8bd30db615142d5862301fa020c9a24039802a130c01680570d2616dc0a785ab08ee138c27080fd024a00bc2a285ab0c46153c9a2808520b20112016c015098600b4024814915e6015c00b808d049600e2041c0850089012600a85b70b5611dc01685450986188c2a685b90b62138402b8039033e02140228f5507fa45ac83740458a8a16ac311868c8073153c29f9235178100b600a805709861a4a00ac04502a2005402b80170106137c016851d057e190402482511762482401c4049805a0afc26f80fd0a3a005c2a6854f087a027c29a81f9241200145ff80e115c100e65b88bff182e029457e401582a2011402b8627002a193400280390a9e137c29f84e3005a147415f8f73009207e4321867b05de2d745d881b685df137c28e854f0a7e138c7b981f9087a) (ReplayFast.packedGroup 6 0x3f6a149c001087d0a4600090b684f700041fb4271800209c211fc00125110466000811883df000413d41cf800211ba0dac001210104560008114832300048c54187800243da0bbc00107a10516000855481fb00042de403b8002012400d84bf0bea03f40bb8085054e420422985c50076102401c8145095e280452b8a5514a2156c8ca8507231d00ee2048039030e1d743ad87590dc640a47da803b13ae4ec40c88a21144e141c1a34191a6b216940c88aad06320b444d141918ab64f642789036807728ac298855b27b200ec2c9418780723e5a0a2c0391c7a3c9c30881450eb61d643678fb5036a4ec424e849b075a166451087eb0fde0a44515417781fa012400d8409007224544a7829d0ab6163c0bb872681fb012407e8ab5157a2aec04d89d7135103f64ab80498946061c07e8305009212a488587470a3e3fe40e740fd830e03f40428305032207bc88587470a3e3fe48ca8a1c83df287c18c8fc503dd06460008305085a42dc2e291030e8e147c9f681910b7e440c3a3851f0ac242c4187832523f2411c4cd41919ff214c20c3c01b0812061c0ae83710e9e1d343a386d30d9e3d4c23d82e107820d4c85e839b049615ac54e418781fa006c25f840926de0214229830506e21d3436781870b7e064451493a7144506460ad83710e8e1bd43a786d326b210ac1838ed30d5616540d090b0830f0c141b8874f0dc628b4298856127b242c419289a681fb006c07e82ad000205d425f83310a52128493081870322186c5ee8617083a111c11f8292855b057448b89070ac201049d185990c0103f6156838301f90b2e2df8319060a411a07ec1ef0e8e147c07e93dd1f350ac62df90b4855b25544a8824b1295006e251801a84d709ac8d4892c84d746a4476836f12890946270891e842718e43a881ef860a442c8d48530838f0bfc171418781520c7402488f682a707bc29841138e7229f207ed195128903b615385de814b061c29840398ae615e4556401b800203f401c801b088e10ec07685db0d6202949eb8fd305420c3c1b181290226236446a867f0d461c5c12688ce8227176c0a98113248e21520a9c0d10b7e17e4419874c82270db429840ed803603f401c83530226054c0e38893117a22c446a80ed11aa236489088cf07fe026c063886c838f071c45783151159071e0e38427042609442ee887084a316fc83a874f084e41c412885dd10f9094638b836484270cec298415390ae212c0a981c7881a22ea0a9c42710aa21142df852a822703f401c943900b103b645185270da24742041c083119503462ac8561111d031621a81530b7e120c83a409f870a223a03dc5d3012201ec3ac8fdc812722cc46e8895117e150c46d4091917214c446a8a9f115901ee31b8fb507fa436c19b405981c2214a01cc00101fa17cc00d84470876016426a82b90bb64f5c35880a51fa60d2404382ef0c3e068438780d1007202444134059803610ec22380fd00b2176c26a8fd3014a0004109861f0d62044c9eb8087069217cc099807b01260cb404f882b20ca439204fc001065a187c35885f3018a071c953809f2835024e15682eb005e03b40498f928427137c0ba40a5a56e0ee202cc44d01fa135400d843b088e0d4c27d82b1015209440ba80a9059613cc02c8489014a161c3a687470c121b3c37a85af08b6084c13590e5127a24fc8438944856300042f9861d0b7a02a41a982b104a3028412884c59276253c48287b50989094605284d70e9e1d1c36986f509c624b41288910856305d4068c0ed0562034227dc1750876111c27d9281224216bc1ff92a7042609ac872893d127e51dc4a244fb800217cc30e85bd22421c448e240c5800217cc30e832d0b7a0314388870f06924712226c01b088e1132271c55909c2441c8e8890a89c32474125892089bf00042f9861d1711135e49a8937049624e2262c931124602dc4a444a9936a0c142b085ff09071d1c28f837c88f74e8c4fd4479809224e222dc913120624e4301892e814b440c052444d854e4dbc39c8307058a3ec4896836080b301644a7421384263cea21ecfb106c110d634b887e8827224445d8561075a0c644668fc31f8e1d642cc8fb52762127a206c45510ed101e22a8882866f0cdc44443fd912222ec81688ae874f0e4c931437d8d2e4eaa1b8d10b220628b2170ca13274626e2148c291247e4f5428686448523172428785e084f319fc29193d483c30c144a9419191f20124493401b8002078413c853101fa17cc00d88b9111e23542df90750e9a40a40c885db27b63f4c4348129062e19fc1509080832316fc83a87470dea0eb4456841302b6115443e83290521006e000853100360ae421685db27b61ac47e990b71346192415085cd025227d416982ff20260b8200dc0010be614c415c842d0bb64f6c82e86b11fa642dc559811d05420adc094830522161d343a3875120521bd47a9867506460dc40b282e303220c3c050801b0c110dc64b183170cfd07be0f78a9084f3078413c80fd06e222f446c837d11624f6c436809b119d0df62f688d9084e172ca1c8881054642f446384d70b824d521b8c00101fa078413c82b9085a176c9ed93d70d623f4c85b836305de0dc41be89b70d1625ba1bed3db06fa0c34345899e8747271c345897a86fb156c283824d0e263e44354872b2716271c3d5897a86e3)) (q (ReplayFast.packedGroup 6 0x3a6c5d782eb198603c474e83cf1d2e0f9c06493ff077a34cc7b684bd03263a646c18143067711646f543379d6e31dc756841519990cce1998cc91d6a0f947594333866633141f18cc686670f9c561430b847a02b2184c58904e50bc624582cd80361342165c505067d0ac6027906084bf0c4c3bb832083f30c0410d87970b2e166c2f5840e815b02b404241f5910e242c12f8a0b0562281c50481f9141a1f7c0148309266625ac8c98a0503ea158a158c25f2372282a0fcc1f91215097e12f890a84d716fc2e393ea84cf113c8fc425f8bee07e4042888684a3006c267422b832e4dba10cc301043107e6a1c8029110d07d626184bb003507ae8e5885b10d21564188885b054646d442d91cb060217ec3a691b703d6114c0b441eba05221840f5886f0bb63f4c094867f10d507ae42d86972395078687c81d6831f174c2ec88b2821f18ac25288db06165192056c7d10051025625180ad205e106c0b3810f10b6077420d84a302ce133404a84952286063a0eec1590109071e0a790cc83570c647d740ad8356106c1ab84a3086610b41d882f1015a49f438782e10c5906ae08784a30356043c7ea84a30c5a129c1a981dd03c20c2c4ae895b095a071a0f0c30b12d107761858962838f257c28b896483574e0c20d83b105e2216c0ac9254831f128c20d83b10a02100c55b8df91e924d42099c1ab28ee266c288899c821f46dc08782ff060221b2087c18f021e106c1d891c52706128c1f9835d06b204ca0c7c1c7031e268c4d4902b2396059437e418f838e3f540c7899913263ce42e9831f0dee46d20c7c5c3021e0b6c251841b0762414479c87510cea0bc443780a1005205940c7848b03624f2a0e3c41b021e0d5c16d8fd509460ec44c689870b860fcc17880ad10c60d6418180290e1e10b41708f39131d06ae4ca83f9132504ce099819d099e122c0ac800710d104ce95b8378821f043c251927d11e1043e08788f311ce04cc0b2884282673f5412f88e8821f128c20d83b12706495417840cd84560f32062c1a703520cac06640c38622220a04fc6e11e8200ba041c9f90106259a04ec87d10fe020e04d830c8037129400d404989de0f6a01cc8cd10fe228438288ae8037006c01c8049021e12fc8bc809f018604cc0d587550ade027409c8083018a21f41808400835704cc04e813903561fc40628082835722b4465889f0e0a21f20b4c86d10c2216c8da932910c5030e00d80390092128c25f810f0052468c2ed809f0be610b41dc81b51fa64f5c15b81a1072e1dac061409fa2f2102420d903902b204cc04e81390b7e027c34e814b915a115443e4139919e026c46a413391b214c443f878b10d5043e25f917906520ccc3f3929f02de4bdc39881ab029644240f5410d90aa115442540498092006c204885710a2214c42a82470946211a062c2950a0e099a04ec86d10d2092c4334091861a092c4814049812200e400d8049094612fc04e80c520f21312062c93b129e24544788905129202a43f8855b059902767df894f11e2252404d895280f7295414a897a8093006c01c8049094612fc03d4093885a4f5a03dc07b1ee10126251801b012200e425f8fbf0812414c03d809d1fa6135c12880490126474204ed0e7027204cc230908881271bec31c87170ea209aa024c90b125e0124496407b8bb601ea048c039003612fc7b185c52072106c03d893b253e40e44a98091064e24544988565120902464a78915013a24c203dc4d7081201ec0488093125a24ac123890a8127109c049824b122201044804093861a01044874091925e109c4898041120501ee2048fbf00f6024c048892c812701ec2df8409084e024448893b10f3902462df85590cfa50443a786e30b1e1ce449e407b881214c40f088ef0cfa0d02024c247125500e603d804900722a5c5498a8f06be2a244eb8507104a263203dc039009224ea02cc2d713d101262518049007222e445f82b11175012602480390b3e283c2988a850ac20b2a024c039003610245098a91152a091c545403b8e7222d201cc03900762374251801b11aa15cc02c8453097e102444987bf075a01ec45184af11b2500c3ae86d325d201241e1407b91aa15cc20488cf11b2173c283858f0e561c9c7c8851f282a4ebc7cd93ed06c6077442b830f03ea21b202cc8b1021e50ac20d88a2809338f479380dd07161a3a01dc4a300f600e400d80d100763ee4024889f05622282024c0d1083a107c0628059082616fc2fc87470a3e01248ca88ca809316fc16d8fa702d20c3c024885a8077102401d407b8072006c20484a3012601ec04881f9095a0cdc12388aa8127102444a88b311ae216408681cb03f2024c2df815b0d3a21bc9de8406821b22cc2138895075a043424c835325fe1bea024c4731f2a4fec0978b228077225446b88db048e234201cc4a30092006c204803b067602141ad831900721b5425783af0afe3f3c3ae875b0eb21b5c8148fb507d6400c3ed83630b4a27e423a81290cfd00e618c80390ba60f547cc83ad0eb61d6481486cf1f6a1aa40e3815b02ca1e941a3812921dd071e24f8599038e0d1e4fa861913f10cee01d8049003612fc0ba895704aa0c641988dce84ab059448240018002095218ec00107210b9600082e4862b000441642eb80024b0a170c0010d61016e000805a85a300041f742ad8002) (ReplayFast.packedGroup 6 0xf43bc87810f1a15640a5879300a211cc7dc877a807b1e340a587931ff21d64354875d0dc61564032801f060216747f98785042e159c87281db1e8a13fc05893c70079056624582b082971e343c787890296026c0f5414b8f1e1e242b88051009a161c112941b051a0a3c19385b506021de20a0c06500d2098c14a8140803b007451240cd91820c1417f89f881670c5c0f5408780e250e404393db0a6205640a588d4810f021c0388531287227d4151864913462ab4317870721c1021ea1c8071010e258ca1c807110fa01c4a1c81dd019a14c41f6830c810f01c40438095843214c2043c07110d22624041c31105460c049d18165031501c60f0858500e2020c0598169012a07cc0db85db091610b47e982b1010d06de2c280b3036d07ce95b81b683c305a4041807127be4f6c2e2815905460c440e288bb115e146c46240b3852a02ca0dbc15903d505a60db828f02d20cac06387e3045a3eac9f84169836e0a540b441c585460c042ac85bf08aa43ec851869f0e7646bc28c827882d303340ac8168836f01c4188807101060c048258559232102ce18085590bde15dc10d8313036e17ec2cb859b04be0c8405986ad0dc61bcc9ec83a91f5106de10d85770bde1d3c3a386950dc63d4c13793d90a6e02cc204937a8107020c0f081f3036e01c42e681590bde16147ea81eb0f7e0cac0e288ce83e7056446c41e1810605640e8c13911b106de041815911b2020c0ac81e100e217bc2c285cd036e074419581c520be0a245368a89235e109c151913a83c3155c46341d1836e17340f5943d118d06de2e088c68107122c15880cd09164adc2ed8083085a3f4c043d3d70336021c00d8448835b17342e0943a828b1c3c07e41158ada089c0a240cd8ace4adc2ed85f3091610b47e98fd522fa4f5c0cd811506e6094406681b6810716149b4819d035901c6a1c80830ab217a42c2830d00e20cac9ef93db0b8a05640e2887e80e350e41868571010617cc0e887d910fe25940ee8305052a176c7e981b500e2102417741d1861a15642df850703a207ac8d7908f218d07462b4830c810750e4041943927b6056444041c589f23e4439580c7038a4dac10b932a838b13642b8850709f21c4c7c8871f0e560ea47c240cf84c6033c33281d0837f15640fc41b7883e0b420d6c41b04a1062e16f859900e50626139909e82f30c44480416ba17e44642ed811482830a7c0094117856e03f2082c1c5261d01f6813848480870c643604023874a1fca009ce9b00463a6424580131b06008c74c84bd09723a5c2218d330086330c952816b1c0a03949d48db88087381474e80131b06053402192a91b71010e0a0817b05b9008e0098d83009e11fc00d84c11d3a008c22984571d1e47a474b838f1a66050c021811718dd010e01a80131b06194c6dc8e9d1d2e052417a8181008606ec0cc8f6f19860f9c89992af0cae3a2c32181f30729010e00991191b05008e0098d83009e11fc00d81490046064c7f64023820a004c6c1804f08fe006c260802318de3a5c74e80131b0605240218cc301d606640de404387ce010a011cdb90026360c027847f0036130474b838f1d3a2ebc11f8cc301920f9c044903b0cae1bbc0118d3302861212011c0131b06013c23f801b09823a5c1c78baf047e330c6dc8e9d07ce02e41de92bd004604140a490e70336111c741807d1062073c09b41058026360c027847f003604140bc8e7a822f0d0473d41058026360c027847f00360524082819921ce3fb40df41058026360c027847f003631bc6618105037e04460888193217d04160098d83009e11fc00d8e9d09823a5c1f3838f001e111c6dc8e8b077e02e2009c129020a381474d80131d2e12e474e8e9908b2045c00d804d003e0ac492287a318de00a40c581ad1cfd045e0828e9b00263a5c25c8e991d3a116400d82b10efd004e08b8e99071e062466181051d36006c0298e8f08ba004c7a34117822e110c74d4189809a045c0828e9b0886006a08bc1051c0a03946998101022e0ad48f641179a6604040828e0501ca078474c811702f647b208bce9b022e128c9534117820a36e40808e0501ca47b40828e9d022e117c747839908a6381409481891cfe06dc0d68fb106f106de0148174822f041474e8e0501ca04f45d787230cda19bc33386cb0cb21acc33b81b7031239fc1758e8f0732082466183e7237612dc18d8e83022e430c176831d00510826953824f0ada09047b281ef04110bae4bb833b25310786082840908fe1352082c1e11d2e0bac6dc81051d3612f474e8e9908b248b20efc027069a077a19dccc3077a4a9a175ce9b05d63a2c0f08e97097a111c74e8e991a6611641c7845085d70d74699813b03c23a5c1ab8baf06be0d941758c6f05ea3a6c25e8e9d06763a621b2c1e11d2e0d7c1ab838919860324950435f87c2458c66183e71d390d7674e81e11d2e0d5c1c48347198603241f392a086af0ef41df93ff18dd0d1e085819522210a060c392a682ef06a40d3923104fa0a040bb41e189823a6a0bcc0f11eda078474d408f8216023c858817883c30d042c584c11d2e12f474c838f1d3a0af415f82b31b72002c6c1819903360bdc741802925f2468c0f0434182aa03c469983411b72040c74d8e9d098212f40de8e971d32050c1c781210016197c6c190230332330c06484688683)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2be800f0205047e25c8ed68207063c76b400f9db2061c7688103001e0f9c0228cd0801f040c8738bd10206003c6e581871da2047c229819919a2036c89986570d7a3b5c2238ec7256a3b2c75182b3039d040e1238ed3030e3b4476c8d45028608ec66880db07ce05240c98dcb020644cc32b8663024108ee1268d4517a208fc11d4149849a35140a481bd01e208ee33c823a849b091c08f84531da6061c768838f1a8a04446e581032065047e88c8653048e3b640cc819b23d23b5c2608dcb1a8a040c7698cd11da2036c1f391330cae198c86f8029023d091e25e8ed6847704446e541d1a25201dc7b6418f8972006a06bcbd101ca038c06b8ed11cfe3344953856d078e08ec13d82712461061e2608ed6821f11b40da40fb89ba136c3b040af815608942b6865104b202bc0ea804e80770934128810f00f2061c07d85750ab63eec45d85bf0b8e0cd4a198511007621da0c3c8dd117a156c2ba88d90b8e27343ae86e30b1e141c46740fb80f2236c2df82510ab6061c46d84ff0a22168a03cc0e1049a0944087825f00f207ac0e8855b09b223fc393871d01c2091ca1c887e80f30934128810f04be0eac2ad8587248e4f6c19585c500f2089c1b480fb04da236207dc55b0a0e03ec372938a80f30cac9ed8587031e09b446c8079117909b62ba85e9021a22ec25584e484bf233446785bf01c222dca17869d04be22aa0e2c3110389099e26684d120a62e3212fd3db03d5061e8df938a821f12940c3810f07a5061e306818684a3097c12881871145097e1288701114509461a78251049a22842df855b237e163a128c8a10a0e2272126c25f08162264205874f0e2e093444b87470dea094481688a106962272126c40b04ce2294245889d085a4f5c1b1824d1141099e84e825f84a2102c86d88a084a3102c116d1b71145089e4568219844e101410c4227880a1c044594219915e22c445985bf0432156493f82fd060221d42c18739210a22a499781ea831f087c0c788b284430c64135421f864e42c210cc74d0d9e4e9c455418f880a1ce445490b1061e1834457818f04cd0826260801a83f310c415780fc83e708640f9820903f221fc0148902841308640f9862b13f208244e941f3811607ca104c2190c5607e44408453005224120fcc2190c56082410c808b03e6087c2df81f910e650bc43b41f9843e16fc01481f911f5087e43a802911f108668dc821922f223ea10cd179120a086410f9179044e41c41104227895623da110d1791205087e04389050413021c1044219a0f245e447c4209812224020fcd42f11ed07ce9ed842d0916176c41190cc806f00dc0f5802911bd00de01b91b712cd00de4b2803712c60cd427f851121ca257a01bc96512c616fc4b4842d09164f5c1b180370619078614a8132835b155c28881ac830f49f423591b8821b16fc1b4803681c3214c8db80e0811712fc26184bb036d00563808857002a0a9c1838739210a213c0f58853265e215200ac84503c207ac00a870110ae176c086401590aa17cc00a80fd084a1c042ee8856802b21342c3870110ae17cc3b6877105420aac154883100a2211c2b08855221616fc22a85dd0e9a504c8518429085640a4367808b043e18c433f801520310146028818683c321143808857043221520a2c85310a21c0442b824b10a9007e00f814483bb007c17841b7803e09420d3c01f0599027e00f809e8037007c00d4017803e005a076c01f01d9062e00f84808003007c0004169803e119a0acc01f0ec9050600f8512824f007c23140ab803e02aa067c01f0e8502d600f83508103007c18a406b803e1fb2034c01f0ecd019e00f86ae80cb007c0934053803e121a028c01f0dbd00be00f802e809f007c040404d82ca156486387470dea3d4c171403d807a4f6c014832b216100f6a1c862b010e00f418689590136271201ec62b010e00f4026897b00f609b2026c62b010e1a2c0418972807b0c1417f89c6803f46dc0268053003e0ffc0ac803d00ce0194034806b009e0144042879f0f721eec67287a680a300f40ac80b500a20ae43d140b5807a0564027804d00a6007c1ff879f0ffa00a405a880101361f02028c04f02b2001c00f8053009a01443d68369003a033c784840b09461e6a067c01f00a601340a0845902d1014601e81590571013e0268053003e0ffc3ff803f007a1ebc0ac806700ca01440278069005202143988021016a0b6426191dd053e033c3e3401f831649f400f418b894a007e00f87b9031610243d685710ab200f43d983050a0e475c93f401f803e019c032806900d6477485887d683171ebc00f8053009e4cfc26384c1099611d40c5880c8093012420c401f834e41540ee81a7007a019c032806900d61f5c00f82ed036e108c8e781e0836f00f4029804f0fd207cc25f84b90c0e06da0f9c03d0fd2182c0f0c159010907760d3806700ca4e420d3c03d00ce0194029804f034e131c26084cb08ea0c2c0de41a7a36e4dbc0d387af01821ee43d682210f65069e026804f034d06de23a808482e7016c1624021865200a200fc06700ca008400f804d009e01a403581730e621f5a05ac3270169062e029804f086d02d605a87e1055905a62328f048297143428485308283014c026804f1b2a0f9c652403d807a46dc3c8403d8ee6052c3c685f7007a07ac3168140807b) (ReplayFast.packedGroup 6 0xbe4194830f1fa2080412e85f500de016c0db801101c202bc05d8237041a4b2a05dcccf026502be0ea92cb046e0c1414e406f8c46022c03780e0815b4d9479a40a98c5219a417c409f854e0a4c86240518a1e014204cc8930076235204bc03b112502360eb8eea809b0c0c026406f839220ba032c5f302d501860ab81c680a3175c0a8400980ee0022023c5f503f1011625c8208804b15ec754401f9b9e060c6a5400d801a011400f819117b217d42f99260803f0034023824900a200d4030801f16da0ce45d3401f804a00340238051008a0184032808d254e032c866842d06b211b400f4065a162023407492a702120adc8f4842d021e0b84032812703ae079c9914061801a01440238035008a092428a87fa80a3014406380d700490146022800d216248c402880610049014602281a9001a011c12092a70ada2f640f7806e80970d240ef4047801a011486f8047032246dc0548bc8808f003402290df008e012c04b80510be6075c5ec4097801a011c0259231006a011486f83fb0b0a075c037c02508ea13247754051a54e48c41d8856d011a045420d8fe920f600941a4809f024a0262025c097001a4a9c022803500a215440254051a54e15b40378225011a0a0402883b3055602640a780af00fe07b49928245050902661559447019d025e00692a70a8e1524023823f009706e42b680af1bf217540124047808e003402290df1c32012c04b4047801a011486f81b1012e011c025c04b035101be85682752645012e07492a723d2051c216804b015e48c4030d2b703ad012e03f848d00c9011e6e6817f1d850116006808d01d201840ce81a524fa4dbc025832f001a4a9c0228061033a15b413b827d008e096404b82bf1c1205fc7504047801a0114030819d254e069403780c702ee06cc13b827f049e011c04c8d7502f633d415e8d86813302647008e211c5a37bc1c480e70d1204ec70482bd1a2902660bd8099223a347c15e8e4281331a043338098808f39047298d7d1bee399c73581fb01c6011c09e92d70cda026604c8453052d01be0068061033a01bc08d82bd177901867b38190808b003404680e9169e06440ce81a524fa0114025c087018901160068b4f032206746d481a51ad204f4023936f254e0cbc3d28f4b04fe06cc0bb8db5047236cc9918dd102d237540fb80ff25ae026433692c8801b003402580ad0176003402580eb008a06740308dcc81af122c1e440619ad2053c1678dbd00c236ca05dc00d28de02ea056c171057a36f2025c00d009605c415e804b26bd026601080ac8097012c00680eb029e51d2025c00d01ca012c04c80d721cd012e072800d057a0374072809926be0034075814f037a0adc15e804b004903ce2d485b308ed012e0a780eb037a132421682e10792031c0f8804b1d490396296800d01ba081415982bf225d037600680bb029e037407282bf2466095a072c52d01bb003405d82bd006a150475240d7856e49f4316802501ab10b417040bb801a05c415e935e8133003464d8185002e0af475f404b8332512c0eb848b018e0f22024c25512750036006813501d600d40258049033a0dfc1678d3702aa018463381811a45012e67a8181188500969b78028801b3414627811d014204d40c0800d01d600941bf804b1ad20b3c69b8db302aa01868968f5c80970474050800d026a00d607581992561009609a819d0091003608e80a1026a0604012800d00c202ec6b48099255a00d411884c7009500d60c0811d014204d4030800d017635a401a8181023a028409a8061001a02ec6b48155031a094c15d8daf004a0354391866d221a46c46f040bb8336074201ac181006902660c0811d0142018432b866b0e46114c04c80350461026608e80a1026a44947b684c90615012e10a8dde801b0474050802500c2028408e837f031a094c09a818102aa0aec6d7800d246636d2006c15501aa0a3c13481fb001a0a646f184cb2362012a030c0a1268d012609a80eb1eda34da01ac4591bbd003e01a800f0c42018401a8ed3001e364400b8d4502023d1c01a8ed3002e0e3c1c98ed11db601240c58ea280c3037401a800f0c4100d60078d91002e351408082471c2e035c8f6803501763b2a01ac247002e3b640248ed1013200d40308e1701ae003c6c88d45020204ec1f1845f12ee04ac668866d254e1b2c96840bb802e091c04c8399017603cc0298ea2817700d400981f703fe07ec7308edb020a391201ac2471c2e035c0078d91002e351409d8035008e0394668810b009202641ed8ed102063b6432183e70cae4d3480580bb077a0a549d68e7e8217091c70b80d7001e364400b8d45027600d4023810b25750396072810b8206047c7684103848e385c06b800f1b22005c6a2810107123b1c8f68247002e110420c40e5848e385c06b800f1b22005c6a2813b006a011c95d863507b6039433381a30e4642c4229802881cb005c5e88191013103760078d91002e2afc6a24017802e03740c38ed081bb13a4769838f001e364406e8ed7001e364400b84431da604fc2238ec7068e128c76c862119a24ffc64180d507ce13f2047c10b2226065c04740dd9b96002c76c401789d2069a007c017001e069a00bc103001e385c0a680dd23d204dc6a280ff23da03940718ed11cfe005c75140dd8206003c59d84ea81af037406b8c828207)) (q (ReplayFast.packedGroup 6 0x440c2b086570cb619743a7874d0dde1a4435986d300be105c25b87630b7e15cc2e380fb0e6a1df41528222812f0e3c042845319aa02ec25886570cba1bbc34886b300be105c25b84b304d6059404b812a824b0214229832f03ae3bb46e78ee51dce0e3c0058d93006a335405d83e70962195c32e86ef0d221acc02f8417096e12cc135812502ca025a09bc08508a6065c8ab917f07be044409b81d71dda3b9466a8c891dce364c1c783e7255a04fc03e4137868648cc14d81ed0049028e0518530825f366c031c0631dd6066c268407ba34601ec2684063861e468c097806300f7064c03d8de2826b0a8c06e401da36e0072024d1b7009102668db809880e346dc0384133a36e0daa066d1b7019904ae8db86d4825346dc09c4127a36e4fa2092d1b7074503068db80c0810b46dc0424123a36e0e7a08fd1b7138104768db815c823746dc9b84119a36e418a08ad1b71261043e8db8922821746dc4784109a36e2362082d1b7119d040e8db88d4820346dc49d40ffa36e255a078d1b7120903b68db894881d746dc4d240e9a36e26a2073d1b714e103968db8a5481bf46dc55d40dda36e27d206cd1b7151d034e8db8914819f46dc4db40c9a36e250a05fd1b7132d02d68db89e68037122c00d4059a36e47a40ad8109088e02d404f815d0ba2442c3a686cf217a0e6c2b58058816b03b415382fb08e202d205dccd501b63b92048cf1901b6338a00bc15b0122130431f80bb19c2309c00b80c88177056c06c80db0026324400bc249002e437c182809e80f73bac05d831900f502ee0b38eeb018a131c265815b219a0c2a03ac3b70916001481c85db269602ec9f28075211242fa05dd34b244a4f92059d1b7129d019e268806709a500460088530815b37940458dde801b458c0064065a36e019204fd1b706320d6a039c07304ad025e1ee857d012e0ffc1b181ab0619025e0d880c7006e0c6418682950d75021e8db808681270c6446b409181664efc061407b825e0c3c8d1806302223afc15e85f1001e437c0ae4063861e018c55c407980fe01dc211407380de4c92035c3190b4d0196002862c80630c140704011802200568db89528023005400893c0802b00548dc8953007a038200ac903002225548dc895308f20382008c011028a24e40188953007a240c2dd8303002a1d1c7a98092807b0c1c03d4031802205147a781750b7602ea00ed3e9157500562fe85ff0b32166c297807305cd0016315800500ca0054298801d0062235415183110b9a0bfc01493db068a268c09486a1209900c62988003860216fc15183110b9a115494590fb0d3e1adc39d82d3067e0cf48d780e303fe0e4c001401d82f20a8c2e6894f0b7e115487d869f05a624b40948344802b0194002808b0c5600c4008801d038a00f449d89310182005421382550082191c48a8f4512850076018806b003a071445e401d810e0c440e28097003a07ac0d683b4803b021c451832b27b6089c05f809f119d00460188065000a022c31580790122021c0358011062222ec00e81eb06564f6c11380bf119a027e2558edc81274e8c0704091800a022c315806500f224e41888081809a038203cc953006201ac46c4065800a022c315806500f221f4014848b00d501e6018806b010e21fc2e68079110221c42df85591e8a21e49978511015e00dc1a98421248d01ae04380290312024a032c00512020014048800526f9016e0f98036808f0aa499181d305860814992403d815a0d12018c48b000d007629881bf002314c401e88a0800b42c430e861f000a4dbc17982ed06520c9c2f98119006200440b9801d036e45ac88492ef00de01aa018d3170101001619480650c3a0a441538327008e4b64865934b0992022c2f981b5085e0dd49b782ed262e00c4a24809f289a053c14585250eea4d140698a690009011e19484cb0c3a187c02383d726dd0076153830726de05cc02d801d07d206da008c327224a1afc183936f22ae0042019c1ff0066037c1d38670819724cc0b288fc816b154c11a8233016901be10787a080ab055491991b700a901a643c85a710f9015630680c5019605540d885c700aa01bc0f5836705fa01a40ed80f104ad01be30680c50196015406790cb0662081493a819d00dd033e30680c5019601548658205024649d2065c1550362171c8659233054e4b6410280a905fa0d9c0f5822f064a0f7c14140a9854e449411480a880ab18340d8805513de1a1c2d3838680d3439403490bc818b0c3c85880c38632030a05dc4a51bc502be8cf9098815b439c86640059b0e3ac40028eb880df14f4143405ba6de00748588197242a2074862401d80de007402d91b723a618b428e8ec080df474c02d91b700de0a24316807b860a003a037c3bb242614c200ec7c32196016c3e191b70c5a007202dc2290ca210444ba91d3015a0ca400885af0b5a176c30e82f900b601bc3e190ca80df3f44332934b00f602bc022840306f602ec21e806e8177147400981e11d8102be7d884b504cd01ee9a584c7000e2e1425e837b1f6220a4222806f86660cda02dc01112ea02b430e85e50f8600768b981a6802325d431191b7015a08a4045832923a6104432882a705f23ec47e88011099619949a592d908060d84865837701c200747508305140201ec362401192ea188c8db80ad0452022c12b91d3054e) (ReplayFast.packedGroup 6 0xbe182804d05fa00c499981eb26de42c439c815b061e013c2e993ed0eb218dc85988b500a20c1402682fd00624ccc0f5804f0ba64fb43ac863721664dbc0b7804702da00bc85881a102b61ce42578f511152226c245837308e9013e17e8031009a0c1439c933303d6013c46d88c9265e235a028c6151f9a1d64a1688b4809f01341828027000a4f84070404d860a00e602680350212008c027822d000a00e41139079025207aa01cc0e100920cac01c404f809a021c070404d806a04ca01cc1eb0e0a041201ac039006a008c026806528ca41e422a8226809b00e40838022807300e421a88da807300d4002917901c100d601a8005009200e4113803b80ea077201cc035009207ac0118453065a021c22a8038806b008c41b8023060207ac011821b0b024732011c87f0076220c01a8871106a008c79887470a3e3fe443e4023806a21fc011887c807700d4438809d00b500d6070887f106a013401d888310fa01c401a403b807621cc43f85c7106a16fc2518fd507e621e41a9855d10fa1444057403b906a00ec43e404d90fa0384026888300920cac04e81ea809b20d4110887e8077339443b4035860216fc43980350186047488f938500d100d62c180d5044e04341864023806a00ec0268301004500d601a804d0b7e504484e811c809b0264099803580e20382016c295006a00b4075403581d60bf41838037009e269c01a830f009a262a027c53b01d5012e29880b300062402024c00520ee00d600291a3009642c401a80490052089c44f887d03d61c14465404b8096012449b404b809200148d1803511da251448f81e31259012600291a3000e00d42f98049034e42c40dc802903d6086404e83111dda3b9c22b84591dbe364c85282e4809300148d18007034e42c49ae80050026051401a91a3052a00dc47288eb11ce1e5405b88e2808703b404d8014807f001403a81a6804f0014858803f034e0ca42ed8007016603841828026807f42c41948327000a4d740a28013007a046a01ac005253d00b61828065001d009e85883070c3a003a011c0231372033c4d98027227a26ba013c9b5019e008c4dc90e509fe0cd44d9402391ea26b406789b50b7e26cc04385591356008c84b81f48047033c2df93db040600da00fc22b2161005e2648017088601dc8b98ebe802f131c25e8445003e00b401380170992067c01181cb1e5100b61cc804b06f1009e09683fe8047001c8bc808724620e8401f889e803f111426484bd098e005c00f800707b224a4447401f888a132425e84c7002e0f6449488951122015475f4017829e005c0de801b810a00a426487b0802f0a2c18380288017002c1858017033e134a00bc00b061603d400b847f092a124c26384450872013c85e936f03aa39342c88eff182a378c17e81d901fa032c2dd80490b8a139c2a54017833e1342005c48b099a134407c914d00c202c4013936f213e0e74906804f21ca0844011807920724b640b0832f011900060458085003606ec000800f0016044491290df023a005c18c801e802f0004042801b011606ec00592250222437c007811d019a111c85e851d060a027c093811f1ddd002e01680850036122c022808b0016021423a8453032e4dbc10380168017021400d80010916449ca24802d0116003c0d7808f011642c4005402d8116000400784a3010a006c245819d09ee06640ca912705ee5124005c073060a0afc04f8ea88003128c042801b0376122c22980450116124417e8307026e0494131800108ea00d400b80c7284e09cc15e90bd0a3a37041c68ebb0016362a00bc03506c606bc1878017005a0f8413990bd0a3a0e3402183e71e32002c6cb4043994e148c67140359e4e3c846ce880f1bc900b600b802d1e32365c670813f0112452405e402d805a329c2768ce2805b036c258865d0d221acc25b84b302ca0c347d784ff029651dc872841713ca092c05a4017995637746b58dd9237604fc1c7807c8003022c02280850946006c24582fd060e12440dd8137024a098c2299225006a04c404b8001002e02b46558db11bba37646e780db23760e3c021809f0cae197434286ef0d221acc02f848506aa105c25b85bf00ba15cc0e081e8800310b41f0803f08e20004139905d022e2c041f38c04800311c42168c1b039e045c1e582a907020c2400040178946021400d803503764894045804509160bf41838491026e04941318453002e3c9c7908eed19d60e3c021809f0112036c05e80b90cae19743778691090a105c0a1802d00b2358a00bc0850946006c183808b008a122c17e8491037604dc0929225006a025c13184530232005c7728f1919c239246008043013e022405e849702ca195c32e86850dde1acc02f84b7221616fc2e3860f0e9e1d3439a871703860734028830c802f0214251801b060e022c022848b05fa12440dd8137024a489401a8097002e02447738ce30086027c04484b102ca195c32a8685203a392c88e8e6d0146092410e8c95088e210405340a3a3ee4ff418684f501461ae44df4097848611f200bc08b0946021400d80351ede06ec912804509160bf41838491026e0494131845302320e3c04b8043013e057c0b28163017603ec24286ed0de219840908ca3057a0b042238017217632d466b851d03fa49ba07dc143199a0af465140bb892e0e3c22580db0962))) (q (q (ReplayFast.packedGroup 5 0x1834a1c80428023019401380190c1a010c00880170b7e142ca274031801a0772011c23d010900860918042803b00fc024401b8042021200cc0230032006c00e8085091600c200dc01d11ae006401189d7003600bc2e981eb27da1d6431b90511186011c2ff4023806a008c00d803b0eb218dc052403b806a00744fb837d0035007600c801d003600140439179004e25e404a89c28033007401e8019001e012a00cc03b003601b400c403b803a00f400d85610aba24447ea893e803325444a285cf0af2006c0178018803b0134070801b009a00742508951007624b410991d0809b01940268049004e013a026c3e1003a006c026808511ae015c4568fbb190e00bc44787591e8a18dc82888c2809b006c0ee81b10a62014446b809300990146245800100c6035a027c03b009d009e01393e0806b006c00e80830069011e7a280d10035007600e89d9008e298429884550035007640d804714c2006c29885bf00ca00bc00e874d0e8e1d4c81486cf0a3e18ec0288a91004e4f8449b4047926e014c5488047003600bc02c89890c261d6431b9051022501664eb804680a7011c21685db0521011e4ec804700360c0c45c4047808e1d1c7a988b913b2006c181815306464f6c49b401d803641442fd8a7d0ac20072023c01b20a2440c53e801d9e8a283a00dc0650166006c06f8531003a011c18c80531dda08ac0d3401b8076006a023c0d90036011c07284af0076037a023c04701be02cc29881270062014e245801a808f021c059401b803602cc023943901bd011e30680b3010a040a00dc01b01be039c06e831f026a03641748102803702cc04380e501ba039c01c855f01b1005e306802f0085003e0028046801b01d402440098992003402c800f0182003402c801b00a6005c0ab81bb02b23d7410592f900120cbc0ce941a8037123c9a5801b00710166054800da196005c18392d90072122c0424009899212f477592d900fe005c25e815703ae03140a0800d0011005e02c804900ea005c2649173041e082c97c86230b5e0b22029c0f7225a014a02cc059060e00e202cc04900ea008496c91728087010c07f4055805e003a021c0550216010c0594055843e00ec02c80d3022a03c4080842700a901662c380b3000a1d540038059094614ca02cc005043e161c3aa8115007a0404078855f01c1015602080e0807b00f447b8311021e247c040891a807b043c0708055124a001401e4055923e03842cf810e80a3172c9f6802f0b7e465418c91af27aa39f40f2804d05960e4c0ff845901c60b52018c01f0061013e010803880770124002803a809b00bc4f74047804e3d8a018c065034d) (ReplayFast.packedGroup 4 0x2e2638045002a065c0ce801b003a03cc893847526de0cbc1cb8ff102b2075416380d703720e5c0558013044a098c263804508360fc40b0800b23ea33a40978f25193600cc7954015898e06ec0dc80450092021423a8397002a106c01287f3085a03bc22440158092021402280d6802300e4007c065060e003c00f80151e364d140a790c4801f0c1c00c800f00220c1c114862900060c9435f90c50886069a008c307054e005403782290c5200448848066802b0c1c00c800f845218a4009800f00230c94001400f852a0012001c0030022240c0018011001e00642ac85bf21d21d3436791af0ad613fc90040118022003a001c0170006159c85e81db1e8a03841a982a30622003c01785fd05be00540b2890c8007005c00782a306220b6c01780e10042157485180030b75008616d800f01960b7a00bc00f0b86166416d802f002e24cc07080cb04c1005e00785bf0b323d1407089390082244a00ac02f0e8e3d4c7f9852f0ea618ec3a38f530e9e1b4c1888ff32736085c29c83c5014205f47f7825a801f006400780c9008601ac00a400f8e720082002c307001e001400c8739017e01ac0754005800a03a4008c307001f019402a40058092003c19380110032005c0139439005e156401e80050e8200c447240278022001401388e6802f)) (q (ReplayFast.packedGroup 2 0x7740144005800a134c26680091d7d00160018005034e002c003808480170774002c0050222008c02284c7033601ea002c4c7037606e4022800b225a48cc7ae8013002a01240428475002e0fd49f88265005a001416b8036802f012406b8084802b06e491980132196082c0dd912d1eba01140cb819d0055) (ReplayFast.packedGroup 0 0x2200640328005000e003c0018029001a0002003c00f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27503 : (runProg 6 (evenMask 217) (s27503,get4 s27503 0) p27503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h64 h78 h86 h90 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s27503 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4544 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),Z5661,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2026,(R Z6669 u64 64),Z2026,Z2026⟩,⟨(R Z3183 u46 46),(R Z7430 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4824 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1175,(R Z5826 u109 109),Z1175,Z1175⟩,⟨Z2252,Z6846,Z2252,Z2252⟩,⟨Z3488,(R Z7656 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4975 u15 15) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1504 32),(R Z6100 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2667,Z7059,Z2667,Z2667⟩,⟨Z3753,(R (R Z7816 u64 64) u111 111),Z3753,Z3753⟩⟩,⟨⟨Z657,(R Z5282 u124 124),Z657,Z657⟩,⟨(R u4 Z1822 4),(R Z6386 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),Z7236,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4640 u109 109) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z5700 u115 115),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u112 Z2071 112),Z6721,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3255,(R Z7464 u46 46),Z3255,Z3255⟩⟩,⟨⟨Z228,(R (R Z4856 u78 78) u124 124),Z228,Z228⟩,⟨Z1235,(R Z5858 u120 120),Z1235,Z1235⟩,⟨Z2321,(R Z6897 u46 46),Z2321,Z2321⟩,⟨Z3575,(R (R Z7693 u28 28) u46 46),Z3575,Z3575⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z5009 u15 15) u124 124),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1568,Z6174,Z1568,Z1568⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z7094 u64 64),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3806,(R (R Z7841 u64 64) u111 111),Z3806,Z3806⟩⟩,⟨⟨Z743,(R (R Z5307 u120 120) u124 124),Z743,Z743⟩,⟨(R u68 Z1860 68),Z6466,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2926 57),(R Z7296 u28 28),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4086 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4726 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z5728 u109 109) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2173 106),Z6754,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3352,(R Z7497 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z321,(R (R Z4889 u78 78) u115 115),Z321,Z321⟩,⟨(R u90 Z1331 90),Z5958,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u112 Z2495 112),Z6980,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3639,(R (R Z7732 u28 28) u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5044 u15 15) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6254,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2740 117),(R Z7133 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3862⟩,⟨⟨(R u1 Z817 1),(R Z5537 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),(R (R Z6530 u28 28) u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2948 57),(R (R Z7352 u28 28) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4775 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1128 86),(R (R Z5792 u109 109) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2210,Z6791,Z2210,Z2210⟩,⟨Z3413,(R Z7596 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z347 4),(R Z4925 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,Z6022,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3692,(R Z7783 u46 46),Z3692,Z3692⟩⟩,⟨⟨Z607,(R Z5230 u115 115),Z607,Z607⟩,⟨Z1761,Z6314,Z1761,Z1761⟩,⟨(R u53 Z2761 53),(R Z7170 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3886⟩,⟨⟨(R u27 Z926 27),(R Z5572 u115 115),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1977,Z6606,Z1977,Z1977⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7393 u46 46),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4600,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z5677 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,(R Z6678 u111 111),Z2030,Z2030⟩,⟨(R Z3207 u122 122),(R (R Z7440 u28 28) u46 46),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4841 u78 78) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R (R Z5830 u109 109) u115 115),Z1179,Z1179⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6855 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3495,Z7665,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z415 65),(R Z4991 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1533 90),(R Z6126 u28 28),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2672,(R Z7067 u64 64),Z2672,Z2672⟩,⟨Z3775,(R Z7820 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z664,(R (R Z5288 u109 109) u120 120),Z664,Z664⟩,⟨(R u4 Z1831 4),Z6402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2848 117),(R Z7246 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4032 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4644 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5704 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u57 Z2100 57),Z6732,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3263 u111 111),(R Z7470 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4870 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5862,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 Z2391 106),(R Z6928 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3591,(R (R Z7704 u28 28) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z493,(R Z5023 u15 15),Z493,Z493⟩,⟨Z1595,Z6202,Z1595,Z1595⟩,⟨(R u53 Z2721 53),Z7111,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3827,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3827,Z3827⟩⟩,⟨⟨(R Z754 u111 111),Z5312,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1871,(R Z6482 u111 111),Z1871,Z1871⟩,⟨(R u121 Z2935 121),(R Z7303 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4100 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4740 u15 15) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1116 86),(R Z5739 u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6769,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3359,(R Z7556 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z328,(R Z4893 u78 78),Z328,Z328⟩,⟨(R (R u90 Z1339 90) u122 122),Z5974,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u112 Z2499 112),(R (R Z6989 u28 28) u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3645,(R Z7750 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5049 u15 15) u115 115),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),Z6270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),Z7143,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3874⟩,⟨⟨Z859,Z5541,Z859,Z859⟩,⟨Z1957,(R Z6556 u46 46),Z1957,Z1957⟩,⟨(R u57 Z3001 57),Z7360,(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4245⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4780 u78 78) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z5802 u115 115),Z1137,Z1137⟩,⟨Z2223,(R Z6818 u28 28),Z2223,Z2223⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z361 68),(R Z4931 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1473,Z6038,Z1473,Z1473⟩,⟨Z2581,(R (R Z7033 u46 46) u64 64),Z2581,Z2581⟩,⟨Z3722,(R Z7792 u46 46),Z3722,Z3722⟩⟩,⟨⟨Z619,Z5234,Z619,Z619⟩,⟨Z1782,Z6330,Z1782,Z1782⟩,⟨(R u117 Z2787 117),(R Z7184 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3954 u115 115)⟩,⟨⟨(R Z964 u91 91),Z5576,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1995,Z6622,Z1995,Z1995⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7398,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4502 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4612 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z5684 u109 109) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2042,(R Z6694 u46 46),Z2042,Z2042⟩,⟨(R Z3232 u64 64),Z7447,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4846 u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1187 32),(R (R Z5834 u109 109) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2275 112),(R Z6873 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3524,(R Z7674 u46 46),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4998 u15 15) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6146,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2677,Z7073,Z2677,Z2677⟩,⟨Z3784,(R (R Z7829 u46 46) u64 64),Z3784,Z3784⟩⟩,⟨⟨(R Z677 u46 46),(R Z5298 u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1837 4),Z6426,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2881 u64 64),(R Z7256 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4682 u124 124),Z35,Z35⟩,⟨(R u117 Z1065 117),(R Z5717 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6738,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3319,Z7477,Z3319,Z3319⟩⟩,⟨⟨(R Z276 u78 78),(R Z4874 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u90 Z1315 90),(R (R Z5866 u115 115) u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2418,Z6940,Z2418,Z2418⟩,⟨Z3596,(R (R Z7714 u28 28) u46 46),Z3596,Z3596⟩⟩,⟨⟨Z532,(R Z5027 u15 15),Z532,Z532⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6218 u46 46),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),Z7116,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3832⟩,⟨⟨Z758,(R Z5527 u115 115),Z758,Z758⟩,⟨(R u117 Z1900 117),(R Z6494 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2939 121),(R Z7319 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4110 u15 15) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4746 u15 15) u78 78) u115 115),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1120 86),(R Z5745 u115 115),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6777,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3380,(R Z7567 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z333,(R (R Z4897 u78 78) u115 115),Z333,Z333⟩,⟨(R (R u27 Z1363 27) u28 28),Z5990,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7000 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3671,(R Z7758 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5053 u15 15) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R Z6282 u111 111),Z1706,Z1706⟩,⟨(R u117 Z2749 117),(R Z7159 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3878⟩,⟨⟨(R u86 Z891 86),(R Z5556 u124 124),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1966,(R Z6568 u64 64),Z1966,Z1966⟩,⟨(R u57 Z3011 57),(R Z7373 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4814 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z5812 u120 120),Z1158,Z1158⟩,⟨Z2235,(R Z6831 u28 28),Z2235,Z2235⟩,⟨Z3441,(R (R Z7629 u46 46) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z371 68),(R Z4935 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1481,(R Z6058 u28 28),Z1481,Z1481⟩,⟨(R Z2608 u122 122),Z7040,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3729,Z7797,Z3729,Z3729⟩⟩,⟨⟨(R Z646 u78 78),Z5259,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1790,Z6342,Z1790,Z1790⟩,⟨(R u53 Z2807 53),Z7195,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z3975 u15 15) u78 78)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5580 u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z2007,(R Z6638 u46 46),Z2007,Z2007⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7409,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4626 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),(R Z5695 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2056 u48 48),(R (R Z6706 u64 64) u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3237,(R Z7457 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4851 u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1205 u22 22),(R (R Z5854 u115 115) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2316 u46 46),(R Z6879 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3547,(R Z7681 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z431 65),(R Z5003 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6158 u111 111),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2683,(R Z7081 u64 64),Z2683,Z2683⟩,⟨Z3791,(R Z7836 u64 64),Z3791,Z3791⟩⟩,⟨⟨Z736,Z5302,Z736,Z736⟩,⟨(R u68 Z1853 68),Z6442,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),(R Z7288 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4074 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4694 u115 115) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5722 u124 124),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u106 Z2166 106),(R Z6744 u46 46),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3337,(R Z7484 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1322 90),(R (R Z5870 u120 120) u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2491 112),(R Z6967 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3617,(R (R Z7723 u28 28) u46 46),Z3617,Z3617⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5033 u15 15) u109 109) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1614 32),Z6234,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2735 53),(R (R Z7125 u28 28) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3858⟩,⟨⟨(R u112 Z791 112),Z5531,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u117 Z1913 117),(R Z6514 u28 28),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2943 121),(R Z7342 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4750 u15 15) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1124 86),(R Z5751 u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2196,Z6783,Z2196,Z2196⟩,⟨Z3386,(R (R Z7584 u28 28) u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4901 u78 78) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6006,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7017,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3686,(R (R Z7767 u64 64) u111 111),Z3686,Z3686⟩⟩,⟨⟨(R u68 Z592 68),Z5224,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1743 106),Z6298,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2755 53),(R Z7166 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3882⟩,⟨⟨(R u90 Z905 90),(R (R Z5562 u109 109) u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1972,(R Z6588 u46 46),Z1972,Z1972⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7387 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4820 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1164,Z5816,Z1164,Z1164⟩,⟨Z2239,Z6839,Z2239,Z2239⟩,⟨Z3470,(R Z7641 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z378 68),(R Z4970 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1498,Z6082,Z1498,Z1498⟩,⟨Z2634,Z7053,Z2634,Z2634⟩,⟨Z3737,Z7806,Z3737,Z3737⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5264 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1815 u115 115),Z6366,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2817 53),Z7219,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z5584 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2016,Z6654,Z2016,Z2016⟩,⟨(R (R Z3179 u46 46) u64 64),Z7421,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,Z4529⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R Z5672 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2027 u111 111),(R Z6670 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3200,Z7432,Z3200,Z3200⟩⟩,⟨⟨Z175,(R Z4825 u78 78),Z175,Z175⟩,⟨Z1176,(R Z5827 u109 109),Z1176,Z1176⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6847 u64 64),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3489,(R Z7659 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4976 u15 15) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1510,Z6106,Z1510,Z1510⟩,⟨Z2668,Z7062,Z2668,Z2668⟩,⟨Z3756,(R Z7817 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z658,Z5283,Z658,Z658⟩,⟨(R u4 Z1825 4),(R Z6390 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2822 53),(R Z7237 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4641 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),(R Z5701 u115 115),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2079 u120 120),Z6725,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3258 u111 111),Z7466,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4857 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5859 u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6900 u64 64),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3577,(R (R Z7696 u28 28) u64 64),Z3577,Z3577⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z5010 u15 15),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u27 Z1571 27),Z6178,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z7103 u46 46),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,⟨Z3809,(R Z7842 u64 64),Z3809,Z3809⟩⟩,⟨⟨Z745,(R Z5308 u120 120),Z745,Z745⟩,⟨(R u68 Z1862 68),Z6470,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2927 57),Z7297,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4088 u15 15)⟩⟩,⟨⟨⟨Z88,(R (R Z4734 u15 15) u78 78),Z88,Z88⟩,⟨(R u86 Z1113 86),(R (R Z5729 u109 109) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u106 Z2175 106),(R Z6760 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3353,(R (R Z7518 u28 28) u46 46),Z3353,Z3353⟩⟩,⟨⟨Z322,(R (R Z4890 u78 78) u120 120),Z322,Z322⟩,⟨(R (R u90 Z1336 90) u122 122),Z5962,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u112 Z2496 112),(R Z6981 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3641,(R Z7737 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z561 4),(R Z5045 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6258,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u117 Z2741 117),Z7135,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3866⟩,⟨⟨(R u1 Z819 1),(R Z5538 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1948 u46 46),Z6538,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2951 57),Z7353,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4776 u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,(R (R Z5793 u109 109) u124 124),Z1129,Z1129⟩,⟨Z2212,(R Z6792 u64 64),Z2212,Z2212⟩,⟨Z3415,(R Z7601 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z351 4),(R Z4926 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1470,(R Z6026 u64 64),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,Z7785,Z3696,Z3696⟩⟩,⟨⟨Z608,(R Z5231 u120 120),Z608,Z608⟩,⟨Z1765,Z6318,Z1765,Z1765⟩,⟨(R u117 Z2784 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3919⟩,⟨⟨(R u27 Z935 27),(R Z5573 u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1982,Z6610,Z1982,Z1982⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7394 u46 46) u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,Z4489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4604 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z5678,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,Z6682,Z2033,Z2033⟩,⟨(R Z3209 u122 122),(R Z7442 u28 28),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4843 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1180,(R (R Z5831 u109 109) u115 115),Z1180,Z1180⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6861,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3498,(R Z7666 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R Z4993 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 Z1535 86),Z6130,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2673,Z7070,Z2673,Z2673⟩,⟨Z3776,Z7821,Z3776,Z3776⟩⟩,⟨⟨Z666,(R (R Z5289 u109 109) u124 124),Z666,Z666⟩,⟨(R u4 Z1833 4),(R Z6406 u28 28),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2871,(R (R Z7247 u28 28) u64 64),Z2871,Z2871⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4674 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5705 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u57 Z2102 57),Z6733,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u112 Z3293 112),Z7472,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4871 u78 78) u115 115),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5863 u115 115) u120 120) u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2412,(R Z6931 u64 64),Z2412,Z2412⟩,⟨Z3593,(R Z7710 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5024 u15 15) u115 115),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1599,Z6206,Z1599,Z1599⟩,⟨(R u53 Z2722 53),Z7112,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3828,(R (R Z7851 u46 46) u64 64),Z3828,Z3828⟩⟩,⟨⟨(R Z755 u111 111),Z5521,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u53 Z1874 53),Z6486,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2936 121),Z7305,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4102 u15 15) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4742 u15 15) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1117 86),(R Z5740 u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6770,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3373,(R Z7560 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z329,(R (R (R Z4894 u78 78) u115 115) u120 120),Z329,Z329⟩,⟨(R (R u90 Z1340 90) u122 122),Z5978,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u112 Z2500 112),(R Z6990 u28 28),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3647,(R Z7753 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5050 u15 15) u115 115),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),Z6274,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),(R Z7144 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3875⟩,⟨⟨Z864,(R Z5551 u109 109),Z864,Z864⟩,⟨Z1961,(R Z6558 u111 111),Z1961,Z1961⟩,⟨(R u57 Z3002 57),(R Z7361 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4781 u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,Z5806,Z1146,Z1146⟩,⟨Z2224,Z6823,Z2224,Z2224⟩,⟨Z3425,(R Z7619 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4932 u15 15) u115 115),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1474,Z6042,Z1474,Z1474⟩,⟨Z2582,(R (R Z7035 u64 64) u111 111),Z2582,Z2582⟩,⟨Z3725,(R (R Z7793 u46 46) u64 64),Z3725,Z3725⟩⟩,⟨⟨(R Z621 u15 15),Z5249,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1787,(R Z6334 u46 46),Z1787,Z1787⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7187 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,(R Z3958 u120 120)⟩,⟨⟨(R Z966 u115 115),(R (R Z5577 u115 115) u120 120),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1998,(R Z6626 u64 64),Z1998,Z1998⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7399,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R Z5686 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2052 u48 48),(R (R Z6698 u46 46) u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7449 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4847 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1190 32),(R (R Z5835 u109 109) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6874 u46 46),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3536,(R Z7675 u111 111),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4999 u15 15) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1555 32),Z6150,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2678,Z7076,Z2678,Z2678⟩,⟨Z3786,(R (R Z7831 u64 64) u111 111),Z3786,Z3786⟩⟩,⟨⟨Z732,(R Z5299 u120 120),Z732,Z732⟩,⟨(R u4 Z1838 4),Z6430,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2883 u64 64),(R Z7264 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4686,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z5719,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),Z6739,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R Z7478 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z281,(R Z4875 u78 78),Z281,Z281⟩,⟨(R u90 Z1317 90),(R (R Z5867 u115 115) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6945 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3613,(R (R Z7715 u28 28) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z5030 u15 15) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1603 u96 96),(R Z6222 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2729 53),(R Z7117 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3833⟩,⟨⟨(R u32 Z770 32),(R Z5528 u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u117 Z1903 117),(R Z6502 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2940 121),(R Z7328 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4112 u15 15) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z5747 u120 120) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2189,(R Z6778 u64 64),Z2189,Z2189⟩,⟨Z3382,(R Z7574 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z334,(R (R (R Z4898 u78 78) u120 120) u124 124),Z334,Z334⟩,⟨(R (R u27 Z1364 27) u28 28),Z5994,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7005 u46 46),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3675,(R Z7762 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5054 u15 15) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z6286,Z1712,Z1712⟩,⟨(R u117 Z2751 117),Z7161,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3879⟩,⟨⟨(R u90 (R u86 Z895 86) 90),Z5557,(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨Z1968,Z6570,Z1968,Z1968⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7381,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4815 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R Z5813 u120 120),Z1160,Z1160⟩,⟨(R Z2236 u111 111),(R (R Z6835 u28 28) u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3446,(R Z7635 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z372 68),(R Z4936 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨(R Z2610 u122 122),(R Z7042 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3732,Z7801,Z3732,Z3732⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5260 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1802,(R Z6346 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2808 53),Z7196,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z3976 u15 15) u78 78)⟩,⟨⟨Z970,(R (R Z5581 u120 120) u124 124),Z970,Z970⟩,⟨Z2009,(R Z6642 u111 111),Z2009,Z2009⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7411,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4633 u109 109) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z5696,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u112 Z2058 112),(R (R Z6708 u64 64) u111 111),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3242,Z7459,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z218 65),(R Z4853 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1209 86),(R Z5855 u115 115),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2318 u46 46),(R (R Z6880 u46 46) u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3548,(R (R Z7684 u46 46) u64 64),Z3548,Z3548⟩⟩,⟨⟨Z436,(R (R Z5004 u15 15) u109 109),Z436,Z436⟩,⟨(R u32 Z1562 32),Z6162,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2684,(R Z7084 u28 28),Z2684,Z2684⟩,⟨Z3792,(R (R Z7837 u46 46) u111 111),Z3792,Z3792⟩⟩,⟨⟨Z737,(R (R Z5303 u115 115) u120 120),Z737,Z737⟩,⟨(R u68 Z1854 68),(R Z6446 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4076 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4702 u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1105 86),Z5723,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u106 Z2167 106),Z6746,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3339,(R (R Z7485 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4880 u78 78) u109 109) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u90 Z1325 90),(R Z5871 u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u112 Z2492 112),(R Z6970 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3619,(R (R Z7726 u28 28) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5034 u15 15) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1620 32),Z6238,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2736 53),(R Z7126 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3859⟩,⟨⟨(R u112 Z793 112),Z5533,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1919 u109 109),(R (R Z6518 u28 28) u46 46),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2944 121),(R Z7346 u28 28),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4770 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1125 86),Z5752,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2197,Z6784,Z2197,Z2197⟩,⟨Z3388,(R Z7586 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4902 u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3689,(R Z7768 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z599,Z5226,Z599,Z599⟩,⟨(R u106 Z1746 106),Z6302,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2756 53),(R (R Z7167 u46 46) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3883⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R (R Z5563 u109 109) u124 124),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z1974,(R Z6598 u64 64),Z1974,Z1974⟩,⟨(R u121 Z3037 121),(R Z7388 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4821 u78 78) u115 115),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R (R Z5823 u109 109) u115 115),Z1165,Z1165⟩,⟨(R Z2240 u111 111),Z6841,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3471,(R (R Z7642 u28 28) u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4971 u15 15) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1499,(R Z6086 u46 46),Z1499,Z1499⟩,⟨Z2635,Z7056,Z2635,Z2635⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩,⟨⟨Z653,Z5266,Z653,Z653⟩,⟨(R Z1816 u115 115),Z6370,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2818 53),Z7220,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z5585 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2022,(R Z6658 u46 46),Z2022,Z2022⟩,⟨(R Z3180 u64 64),(R Z7423 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4590 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),Z5674,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2028 u111 111),(R Z6672 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3205 u122 122),(R Z7433 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4838 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,(R (R (R Z5828 u109 109) u115 115) u120 120),Z1177,Z1177⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6852 u46 46),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3491,Z7661,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z398 1),(R Z4977 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1516 32),Z6110,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2670,(R Z7064 u46 46),Z2670,Z2670⟩,⟨Z3757,Z7818,Z3757,Z3757⟩⟩,⟨⟨Z660,Z5284,Z660,Z660⟩,⟨(R u4 Z1827 4),Z6394,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2846 117),(R Z7242 u28 28),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4642 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5702 u120 120) u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2083,(R Z6727 u46 46),Z2083,Z2083⟩,⟨(R Z3260 u111 111),(R Z7467 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z250,(R Z4858 u78 78),Z250,Z250⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5860 u124 124),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6910,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3579,(R (R Z7701 u28 28) u46 46),Z3579,Z3579⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z5011 u15 15),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1593,Z6182,Z1593,Z1593⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),(R Z7106 u64 64),(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,⟨Z3823,(R (R Z7845 u46 46) u64 64),Z3823,Z3823⟩⟩,⟨⟨Z748,(R Z5310 u124 124),Z748,Z748⟩,⟨(R u68 Z1863 68),(R Z6478 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2928 57),Z7298,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4090 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4737 u15 15) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5730 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u106 Z2177 106),Z6764,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3355,(R Z7530 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z323,(R (R Z4891 u78 78) u124 124),Z323,Z323⟩,⟨(R (R u90 Z1337 90) u122 122),Z5966,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u112 Z2497 112),(R Z6985 u28 28),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3642,(R Z7744 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5047 u15 15) u115 115) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,Z6262,Z1659,Z1659⟩,⟨(R u117 Z2742 117),(R Z7136 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3868⟩,⟨⟨(R u65 Z840 65),(R Z5539 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z6546,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2999,Z7356,Z2999,Z2999⟩,Z4230⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4778 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R Z5794 u109 109),Z1134,Z1134⟩,⟨Z2215,Z6798,Z2215,Z2215⟩,⟨Z3417,(R Z7604 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z352 4),(R Z4928 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1471,Z6030,Z1471,Z1471⟩,⟨Z2560,(R (R Z7031 u46 46) u111 111),Z2560,Z2560⟩,⟨Z3716,(R Z7786 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z609,(R Z5232 u124 124),Z609,Z609⟩,⟨Z1770,Z6322,Z1770,Z1770⟩,⟨(R u117 Z2785 117),(R Z7172 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3930⟩,⟨⟨Z940,(R Z5574 u124 124),Z940,Z940⟩,⟨Z1984,(R Z6614 u46 46),Z1984,Z1984⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7396 u64 64) u111 111),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4608 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),Z5679,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2036,(R Z6686 u64 64),Z2036,Z2036⟩,⟨Z3211,(R (R Z7443 u28 28) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4844 u78 78) u115 115),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1181,Z1181⟩,⟨(R u106 Z2270 106),(R Z6870 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3500,Z7667,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4994 u15 15) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6138,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2674,(R Z7071 u28 28),Z2674,Z2674⟩,⟨Z3778,(R Z7822 u64 64),Z3778,Z3778⟩⟩,⟨⟨Z669,(R Z5290 u109 109),Z669,Z669⟩,⟨(R u4 Z1834 4),Z6418,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2878,(R Z7253 u46 46),Z2878,Z2878⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4676 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z5706 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6734,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7475 u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4872 u78 78) u120 120),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1279 121),(R (R Z5864 u115 115) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z6933,Z2413,Z2413⟩,⟨Z3594,(R (R Z7711 u28 28) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z523,(R (R Z5025 u15 15) u120 120),Z523,Z523⟩,⟨(R (R Z1600 u91 91) u96 96),Z6210,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2724 53),(R Z7114 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3829,(R (R Z7852 u64 64) u111 111),Z3829,Z3829⟩⟩,⟨⟨(R Z756 u111 111),(R Z5524 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u53 Z1879 53),(R Z6490 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2937 121),(R Z7306 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4104 u15 15) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1118 86),Z5741,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6773,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3375,(R (R Z7563 u46 46) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z330,(R (R (R Z4895 u78 78) u115 115) u124 124),Z330,Z330⟩,⟨(R u27 Z1353 27),Z5982,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R (R Z6991 u28 28) u64 64),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3649,(R Z7755 u46 46),Z3649,Z3649⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5051 u15 15) u120 120) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z6278 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2747 117),Z7156,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3876⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5554 u115 115),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1963,Z6562,Z1963,Z1963⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7366 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4782 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z5809 u115 115),Z1151,Z1151⟩,⟨Z2225,(R Z6825 u46 46),Z2225,Z2225⟩,⟨Z3427,(R Z7626 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4933 u15 15) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1476,Z6050,Z1476,Z1476⟩,⟨Z2602,(R Z7036 u64 64),Z2602,Z2602⟩,⟨Z3726,(R (R Z7795 u64 64) u111 111),Z3726,Z3726⟩⟩,⟨⟨Z637,(R Z5250 u109 109),Z637,Z637⟩,⟨Z1788,(R Z6336 u46 46),Z1788,Z1788⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7190,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R (R Z3973 u15 15) u78 78)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5578 u115 115) u124 124),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z2003,Z6630,Z2003,Z2003⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7405,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R Z5693 u115 115),Z1018,Z1018⟩,⟨Z2053,(R (R Z6700 u46 46) u64 64),Z2053,Z2053⟩,⟨(R Z3234 u64 64),Z7451,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4848 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),(R (R Z5836 u109 109) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6877 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3540,Z7676,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z428 65),(R Z5000 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1557 32),(R Z6154 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2679,(R Z7078 u46 46),Z2679,Z2679⟩,⟨Z3787,(R Z7832 u64 64),Z3787,Z3787⟩⟩,⟨⟨Z733,(R Z5300 u124 124),Z733,Z733⟩,⟨(R u68 Z1848 68),(R Z6434 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),Z7272,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4053 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4690,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5720 u115 115),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,Z7481,Z3327,Z3327⟩⟩,⟨⟨Z291,(R (R Z4877 u78 78) u109 109),Z291,Z291⟩,⟨(R u90 Z1319 90),(R Z5868 u115 115),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6958 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3614,(R (R Z7720 u28 28) u111 111),Z3614,Z3614⟩⟩,⟨⟨Z541,(R (R (R Z5031 u15 15) u109 109) u115 115),Z541,Z541⟩,⟨(R u32 Z1608 32),Z6226,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2731 53),(R Z7121 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩,⟨⟨(R u32 Z772 32),(R Z5529 u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u117 Z1907 117),(R Z6506 u28 28),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2941 121),(R Z7339 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4113 u15 15)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4748 u15 15) u78 78) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1122 86),(R Z5748 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2193,Z6781,Z2193,Z2193⟩,⟨Z3384,Z7576,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4899 u78 78) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u27 Z1366 27) u28 28),Z5998,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7008 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3683,(R Z7764 u46 46),Z3683,Z3683⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5055 u15 15) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1734 u42 42),(R Z6290 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2752 117),(R Z7162 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3880⟩,⟨⟨(R u90 (R u86 Z901 86) 90),Z5558,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z1969,Z6578,Z1969,Z1969⟩,⟨(R u57 Z3013 57),(R Z7384 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4817 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R Z5814 u124 124),Z1161,Z1161⟩,⟨(R Z2237 u111 111),(R Z6837 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3456,(R Z7637 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z373 68),(R Z4967 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1495,Z6074,Z1495,Z1495⟩,⟨(R Z2611 u122 122),(R Z7049 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3733,(R Z7802 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5262,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1813,Z6350,Z1813,Z1813⟩,⟨(R u53 Z2809 53),(R Z7198 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5582 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2010,Z6646,Z2010,Z2010⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7412 u28 28),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4634 u109 109) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),(R (R Z5698 u115 115) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u112 Z2061 112),(R Z6710 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3244,(R Z7460 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4854 u78 78) u115 115),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1211 86),(R Z5856 u115 115),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2319 u46 46),(R (R Z6882 u64 64) u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3550,(R (R Z7686 u64 64) u111 111),Z3550,Z3550⟩⟩,⟨⟨Z440,(R (R Z5007 u15 15) u115 115),Z440,Z440⟩,⟨(R u27 Z1564 27),(R Z6166 u64 64),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z7087,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,⟨Z3801,(R Z7838 u46 46),Z3801,Z3801⟩⟩,⟨⟨Z739,(R (R Z5304 u115 115) u124 124),Z739,Z739⟩,⟨(R u68 Z1857 68),(R Z6450 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2921 57),(R (R Z7291 u64 64) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4078 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4714 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1107 86),Z5724,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2169 106),(R Z6747 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3341,(R (R Z7487 u64 64) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4881 u78 78) u109 109),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u90 Z1326 90),(R Z5872 u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 Z2493 112),Z6976,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3620,(R (R Z7728 u28 28) u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5042 u15 15) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6242,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u117 Z2737 117),Z7128,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3860⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5534 u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1924,(R (R Z6520 u28 28) u46 46),Z1924,Z1924⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7349 u28 28) u46 46),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4772 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1126 86),(R Z5790 u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,⟨Z3390,(R (R Z7587 u28 28) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z345 4),(R Z4903 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1450,(R Z6014 u46 46),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3690,(R Z7779 u111 111),Z3690,Z3690⟩⟩,⟨⟨Z605,(R Z5227 u109 109),Z605,Z605⟩,⟨(R u106 Z1749 106),(R Z6306 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2758 53),(R Z7168 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3884⟩,⟨⟨Z917,(R Z5564 u109 109),Z917,Z917⟩,⟨Z1975,(R Z6600 u64 64),Z1975,Z1975⟩,⟨Z3066,(R Z7391 u64 64),Z3066,Z3066⟩,Z4478⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4822 u78 78) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1169,(R (R Z5824 u109 109) u120 120),Z1169,Z1169⟩,⟨(R Z2241 u111 111),(R Z6844 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3472,(R Z7648 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z384,(R Z4973 u15 15),Z384,Z384⟩,⟨Z1500,Z6094,Z1500,Z1500⟩,⟨Z2639,(R Z7057 u28 28),Z2639,Z2639⟩,⟨Z3739,(R Z7811 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z654,(R Z5277 u109 109),Z654,Z654⟩,⟨(R Z1817 u115 115),Z6374,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2819 53),(R Z7223 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4014 u78 78)⟩,⟨⟨(R u4 Z986 4),Z5586,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2024 u111 111),(R Z6662 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7424,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R Z4536 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4598,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z5676 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2029 u111 111),(R Z6674 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3206 u122 122),(R Z7438 u28 28),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4840 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R (R (R Z5829 u109 109) u115 115) u124 124),Z1178,Z1178⟩,⟨(R (R Z2265 u42 42) u48 48),Z6854,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3493,(R Z7663 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z402 1),(R Z4978 u15 15),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6118,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2671,Z7066,Z2671,Z2671⟩,⟨Z3763,(R Z7819 u46 46),Z3763,Z3763⟩⟩,⟨⟨Z663,(R Z5286 u109 109),Z663,Z663⟩,⟨(R u4 Z1828 4),(R Z6398 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2847 117),(R (R Z7244 u28 28) u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4031 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4643 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5703 u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u57 Z2095 57),(R Z6730 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3261 u111 111),Z7468,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4868 u78 78) u109 109),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5861 u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u112 Z2388 112),(R Z6916 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3589,(R Z7703 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z5021 u15 15) u109 109),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1594,(R Z6190 u28 28),Z1594,Z1594⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7107 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3826,(R (R Z7847 u64 64) u111 111),Z3826,Z3826⟩⟩,⟨⟨(R Z753 u111 111),(R Z5311 u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1864 68),(R Z6480 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2929 57),Z7301,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4092 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4739 u15 15) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1115 86),(R Z5738 u115 115),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u106 Z2180 106),(R Z6768 u28 28),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩,⟨⟨Z327,(R Z4892 u78 78),Z327,Z327⟩,⟨(R (R u90 Z1338 90) u122 122),Z5970,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u112 Z2498 112),(R Z6986 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3644,(R Z7747 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5048 u15 15) u115 115) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z6266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2743 117),(R Z7141 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3873⟩,⟨⟨(R u65 Z851 65),Z5540,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z6554 u46 46),Z1954,Z1954⟩,⟨(R u57 Z3000 57),(R Z7358 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4779 u78 78) u115 115),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R Z5795 u109 109),Z1135,Z1135⟩,⟨Z2217,(R Z6814 u46 46),Z2217,Z2217⟩,⟨Z3422,(R Z7608 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4929 u15 15) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1472,Z6034,Z1472,Z1472⟩,⟨Z2576,(R Z7032 u46 46),Z2576,Z2576⟩,⟨Z3719,(R Z7790 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z618,Z5233,Z618,Z618⟩,⟨Z1776,Z6326,Z1776,Z1776⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7177 u28 28),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3950⟩,⟨⟨Z944,Z5575,Z944,Z944⟩,⟨Z1986,(R Z6618 u111 111),Z1986,Z1986⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7397 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4610 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z5683 u109 109) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2040,(R (R Z6690 u46 46) u111 111),Z2040,Z2040⟩,⟨Z3231,Z7444,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4845 u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z5833 u109 109) u120 120),Z1182,Z1182⟩,⟨(R u112 Z2273 112),Z6872,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3505,(R Z7672 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4997 u15 15) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨Z2675,Z7072,Z2675,Z2675⟩,⟨Z3780,(R (R Z7827 u46 46) u111 111),Z3780,Z3780⟩⟩,⟨⟨(R Z676 u46 46),(R Z5291 u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1836 4),Z6422,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2880 u64 64),Z7255,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4678 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z5707,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6737 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3317,(R Z7476 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4873 u78 78) u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1280 121),(R (R Z5865 u115 115) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2415,Z6934,Z2415,Z2415⟩,⟨Z3595,(R Z7712 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z526,(R (R Z5026 u15 15) u124 124),Z526,Z526⟩,⟨(R (R Z1601 u91 91) u96 96),Z6214,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),(R Z7115 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩,⟨⟨(R Z757 u111 111),Z5526,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u53 Z1885 53),(R Z6492 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2938 121),(R Z7316 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4108 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4745 u15 15) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1119 86),Z5742,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6775 u46 46),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3376,(R (R Z7565 u64 64) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z332,(R (R Z4896 u78 78) u115 115),Z332,Z332⟩,⟨(R u27 Z1358 27),(R Z5986 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6997 u46 46),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3651,Z7757,Z3651,Z3651⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5052 u15 15) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),(R Z6280 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2748 117),(R Z7157 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3877⟩,⟨⟨(R Z888 u26 26),(R Z5555 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1965,(R Z6566 u64 64),Z1965,Z1965⟩,⟨(R u57 Z3010 57),(R Z7369 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4401 u115 115)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4783 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R (R Z5811 u120 120) u124 124),Z1153,Z1153⟩,⟨Z2230,(R Z6828 u64 64),Z2230,Z2230⟩,⟨Z3430,(R Z7628 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4934 u15 15) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1479,Z6054,Z1479,Z1479⟩,⟨(R Z2607 u122 122),Z7039,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3727,(R Z7796 u64 64),Z3727,Z3727⟩⟩,⟨⟨Z639,Z5256,Z639,Z639⟩,⟨Z1789,(R Z6338 u111 111),Z1789,Z1789⟩,⟨Z2806,(R Z7191 u28 28),Z2806,Z2806⟩,(R (R Z3974 u15 15) u78 78)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5579 u115 115),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z2004,Z6634,Z2004,Z2004⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7407 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5694 u120 120),Z1023,Z1023⟩,⟨(R Z2055 u48 48),(R Z6702 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3235 u64 64),(R Z7452 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4850 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1202 32),(R Z5837 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2308,(R (R Z6878 u46 46) u111 111),Z2308,Z2308⟩,⟨Z3545,(R Z7677 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z430 65),(R Z5001 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z6156 u46 46),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2681,Z7080,Z2681,Z2681⟩,⟨Z3789,Z7835,Z3789,Z3789⟩⟩,⟨⟨Z734,Z5301,Z734,Z734⟩,⟨(R u68 Z1851 68),(R Z6438 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2916 57),(R Z7282 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4066 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4692,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5721 u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u106 Z2164 106),Z6742,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3331,(R (R Z7483 u46 46) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4878 u78 78) u109 109) u115 115),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u90 Z1320 90),(R (R Z5869 u120 120) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6966,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3615,(R (R Z7722 u28 28) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5032 u15 15) u109 109) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1609 32),(R Z6230 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2732 53),(R (R Z7124 u28 28) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3854⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5530,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u117 Z1909 117),(R Z6510 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2942 121),Z7341,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4749 u15 15) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1123 86),(R Z5750 u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2194,(R Z6782 u28 28),Z2194,Z2194⟩,⟨Z3385,(R Z7577 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4900 u78 78) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1367 27),Z6002,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3684,(R (R Z7765 u46 46) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z590 68),(R Z5056 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1738 u42 42),Z6294,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2754 53),(R Z7163 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3881⟩,⟨⟨(R u86 Z903 86),(R (R Z5561 u109 109) u115 115),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1971,(R Z6586 u46 46),Z1971,Z1971⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7386,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4818 u78 78) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R Z5815 u124 124),Z1163,Z1163⟩,⟨(R Z2238 u111 111),(R (R Z6838 u28 28) u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3469,(R (R Z7639 u28 28) u46 46),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z377 68),(R Z4968 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1496,Z6078,Z1496,Z1496⟩,⟨Z2623,Z7051,Z2623,Z2623⟩,⟨Z3735,Z7803,Z3735,Z3735⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5263 u115 115),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1814 u115 115),(R Z6358 u28 28),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2810 53),Z7200,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z5583 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,(R Z6650 u64 64),Z2013,Z2013⟩,⟨Z3158,(R Z7419 u46 46),Z3158,Z3158⟩,(R Z4522 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4638 u109 109) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R (R Z5699 u115 115) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u112 Z2065 112),Z6716,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3246,Z7462,Z3246,Z3246⟩⟩,⟨⟨Z225,(R (R Z4855 u78 78) u120 120),Z225,Z225⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5857 u120 120) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2320 u46 46),(R Z6883 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3574,(R Z7687 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z5008 u15 15) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u27 Z1566 27),Z6170,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z7091 u46 46),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,⟨Z3803,(R (R Z7839 u46 46) u64 64),Z3803,Z3803⟩⟩,⟨⟨Z742,(R Z5305 u115 115),Z742,Z742⟩,⟨(R u68 Z1859 68),Z6462,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2922 57),(R Z7292 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4721 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5726 u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2171 106),Z6751,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3351,(R Z7488 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z317,(R (R Z4882 u78 78) u109 109),Z317,Z317⟩,⟨(R u90 Z1328 90),Z5954,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u112 Z2494 112),(R Z6978 u46 46),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3635,(R (R (R Z7729 u28 28) u46 46) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5043 u15 15) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z6250 u28 28),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u117 Z2738 117),Z7131,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),Z5536,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z6526 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7351 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4773 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1127 86),(R (R Z5791 u109 109) u115 115),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2207,(R Z6789 u46 46),Z2207,Z2207⟩,⟨Z3412,(R Z7593 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z346 4),(R Z4923 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1455,(R Z6018 u111 111),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7023 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3691,(R Z7781 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z606,Z5229,Z606,Z606⟩,⟨(R u106 Z1755 106),Z6310,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2759 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3885⟩,⟨⟨(R u27 Z922 27),(R Z5565 u109 109),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1976,Z6602,Z1976,Z1976⟩,⟨(R Z3073 u64 64),(R (R Z7392 u46 46) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4480⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4823 u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1172,(R (R Z5825 u109 109) u124 124),Z1172,Z1172⟩,⟨Z2242,(R Z6845 u111 111),Z2242,Z2242⟩,⟨Z3475,(R Z7651 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z387,(R (R Z4974 u15 15) u115 115),Z387,Z387⟩,⟨(R u32 Z1503 32),(R Z6098 u64 64),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2666,Z7058,Z2666,Z2666⟩,⟨Z3741,(R (R Z7814 u46 46) u64 64),Z3741,Z3741⟩⟩,⟨⟨Z655,(R Z5281 u120 120),Z655,Z655⟩,⟨Z1818,Z6378,Z1818,Z1818⟩,⟨(R u53 Z2820 53),(R Z7227 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5660 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2025 u111 111),Z6666,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7428,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R Z4540 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27503 ok27503)
