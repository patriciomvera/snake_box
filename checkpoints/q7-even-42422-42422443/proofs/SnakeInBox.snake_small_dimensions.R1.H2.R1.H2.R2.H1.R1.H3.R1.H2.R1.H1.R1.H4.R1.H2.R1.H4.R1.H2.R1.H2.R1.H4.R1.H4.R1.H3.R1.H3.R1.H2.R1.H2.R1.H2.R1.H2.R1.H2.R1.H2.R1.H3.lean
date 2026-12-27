import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s17729 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1080983769819512890) (lf 155655) (lf 155655)) (node (lf 16174686377) (lf 8560262124484747264048) (lf 16174686377) (lf 16174686377)) (lf 1126021967331803290) (lf 3359031)) (node (node (lf 13758472331) (lf 9372026979807314968678) (lf 13758472331) (lf 13758472331)) (lf 101717107974313) (lf 892971) (lf 810743599364210734)) (node (node (lf 12416458905) (lf 140751984681048) (lf 12416458905) (lf 12416458905)) (lf 13490512067) (lf 9445818464107210014928) (lf 14630822008)) (node (node (lf 3825541159) (lf 8191327228716233981974) (lf 3825541159) (lf 3825541159)) (lf 7583965201) (lf 1153060609606975724) (lf 1135007173735530548))) (node (node (node (lf 1597603) (lf 1080981572004216918) (lf 1597603) (lf 1597603)) (node (lf 33538930286629) (lf 1153030368875036732) (lf 33538930286629) (lf 33538930286629)) (lf 729169) (lf 3522881)) (node (node (lf 10805715087) (lf 1022435872601735188) (lf 10805715087) (lf 10805715087)) (lf 9224227824150619963546) (lf 1663147) (lf 112162266718260)) (node (node (lf 12684894357) (lf 828750301896310798) (lf 12684894357) (lf 12684894357)) (lf 7047159881) (lf 2023635) (lf 1144040758115811430)) (node (node (lf 3959808043) (lf 104464746020902) (lf 3959808043) (lf 3959808043)) (lf 680005) (lf 9445881521099734106334) (lf 1080983769416859700))) (node (node (node (lf 1237127) (lf 16913105016) (lf 1237127) (lf 1237127)) (node (lf 9002857884217955877012) (lf 1153049062452035672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 128108474179749) (lf 3359079)) (node (node (lf 12013723795) (lf 1022418281489170468) (lf 12013723795) (lf 12013723795)) (lf 140200551866551) (lf 8523751535) (lf 100064484589622)) (node (node (lf 11476967587) (lf 8191327224318187470862) (lf 11476967587) (lf 11476967587)) (lf 13758980235) (lf 16980549861) (lf 981884786002280494)) (node (node (lf 15906250893) (lf 999902482107449404) (lf 15906250893) (lf 15906250893)) (lf 119311441748119) (lf 3211529) (lf 119860459126838))) (node (node (node (lf 1646745) (lf 131956026048624) (lf 1646745) (lf 1646745)) (lf 135802505322663) (lf 9076870067985174806694) (lf 3424633)) (node (node (lf 963853893275631750) (lf 140749837393976) (lf 963853893275631750) (lf 963853893275631750)) (lf 14161584323) (lf 62129454063665) (lf 14631403655)) (node (node (lf 88858040197222780681601030) (lf 1153024868632461332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027415695) (lf 16577781975) (lf 138553096257582)) (node (node (lf 97318524477583) (lf 140753058922600) (lf 97318524477583) (lf 97318524477583)) (lf 9076798002144061472918) (lf 3211543) (lf 9372026953419035902006)))) (node (node (node (node (lf 1138821) (lf 8855473085556978401338) (lf 1138821) (lf 1138821)) (node (lf 3959857203) (lf 855787295641927736) (lf 3959857203) (lf 3959857203)) (lf 8523604055) (lf 3277113)) (node (node (lf 1171471) (lf 138554572210288) (lf 1171471) (lf 1171471)) (lf 101717040857240) (lf 109412288176133264657432618) (lf 1035923580867362862)) (node (node (lf 12550627475) (lf 1153002877862707212) (lf 12550627475) (lf 12550627475)) (lf 15503777987) (lf 9445818464106941382832) (lf 1035953267547095140)) (node (node (lf 7046897705) (lf 999887088542007322) (lf 7046897705) (lf 7046897705)) (lf 16174948553) (lf 1139548161054703804) (lf 8486340042399976734772))) (node (node (node (lf 172037) (lf 125358956970084) (lf 172037) (lf 172037)) (node (lf 93091568025198314593337380) (lf 1153049060572987452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 843875) (lf 3342673)) (node (node (lf 11879456909) (lf 1022424877619511318) (lf 11879456909) (lf 11879456909)) (lf 173726931304500) (lf 16175177957) (lf 1026919680013271092)) (node (node (lf 103364831690900) (lf 1044923084010487822) (lf 103364831690900) (lf 103364831690900)) (lf 15638012103) (lf 2056371) (lf 138554572316784)) (node (node (lf 1400971) (lf 936845490254381104) (lf 1400971) (lf 1400971)) (lf 5973254165) (lf 141304359002353) (lf 9371972909123995729972))) (node (node (node (lf 1187975) (lf 1144034166481862742) (lf 1187975) (lf 1187975)) (lf 11437512781245968695334) (lf 8707908163813707907236) (lf 3375473)) (node (node (lf 7748434236364146507923) (lf 124807321796646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1144019321196298414) (lf 8523735087) (lf 1144014369836744758)) (node (node (lf 10773348921001831055364) (lf 1153049057485979662) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14698504387) (lf 8523817079) (lf 981886985025568814)) (node (node (lf 1062952877965000868) (lf 122058542678110) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 119311441649815) (lf 3326217) (lf 8855401025763917086774))) (node (node (node (lf 1812045835) (lf 139654889947262) (lf 1812045835) (lf 1812045835)) (lf 9076653869361651925142) (lf 66528037642343) (lf 3539321)) (node (node (lf 1253401) (lf 124807724646468) (lf 1253401) (lf 1253401)) (lf 8338874188302428700867) (lf 13577312604388730732592) (lf 13691297912)) (node (node (lf 127005875314855) (lf 720660612841160726) (lf 127005875314855) (lf 127005875314855)) (lf 14966939847) (lf 13872496543863466164312) (lf 1135032462100693038)) (node (node (lf 105015105904783) (lf 1153018272770555942) (lf 105015105904783) (lf 105015105904783)) (lf 8120901719) (lf 3227941) (lf 963882482926272570)))) (node (node (node (node (lf 1204359) (lf 1080966173204283450) (lf 1204359) (lf 1204359)) (node (lf 12148170915) (lf 140750240546872) (lf 12148170915) (lf 12148170915)) (lf 14967070935) (lf 3473723)) (node (node (lf 1187857) (lf 1022424876948422668) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 1941707) (lf 95666572296238)) (node (node (lf 14698373275) (lf 1153024868095590412) (lf 14698373275) (lf 14698373275)) (lf 1646665) (lf 811059) (lf 138553767010404)) (node (node (lf 15637749927) (lf 1153024869035114522) (lf 15637749927) (lf 15637749927)) (lf 712787) (lf 1720444884832141406) (lf 1026932877306921012))) (node (node (node (lf 1220741) (lf 16913219788) (lf 1220741) (lf 1220741)) (node (lf 101716973625493) (lf 140751985426520) (lf 101716973625493) (lf 101716973625493)) (lf 1859747) (lf 3318163)) (node (node (lf 14027202705) (lf 124806382223408) (lf 14027202705) (lf 14027202705)) (lf 1548475) (lf 16980484325) (lf 138550545784884)) (node (node (lf 1812127759) (lf 1153018271159943182) (lf 1812127759) (lf 1812127759)) (lf 14564335817) (lf 9224480056518695862450) (lf 139646903238776)) (node (node (lf 12550758563) (lf 846777895753318456) (lf 12550758563) (lf 12550758563)) (lf 1761367) (lf 141304291885296) (lf 1135039059573211188))) (node (node (node (lf 1187973) (lf 1135039061854912598) (lf 1187973) (lf 1187973)) (lf 105015777091751) (lf 108203214782563847118798886) (lf 3482023)) (node (node (lf 12147957909) (lf 140754334122032) (lf 12147957909) (lf 12147957909)) (lf 4094107697) (lf 16175194287) (lf 1026922978548154426)) (node (node (lf 12148056227) (lf 846764700808478740) (lf 12148056227) (lf 12148056227)) (lf 1062963875027697860) (lf 8523800679) (lf 119860459061294)) (node (node (lf 1062952877964951692) (lf 972891879459455056) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 118211661586583) (lf 3260685) (lf 138553096323126))) (node (node (node (lf 11476787339) (lf 1080989262948466788) (lf 11476787339) (lf 11476787339)) (lf 1515577) (lf 132506789404873) (lf 3359103)) (node (node (lf 5973155865) (lf 1022431477776384068) (lf 5973155865) (lf 5973155865)) (lf 918844288368394372) (lf 132507191877809) (lf 139651668025470)) (node (node (lf 6715398561535624495238) (lf 972865490509299734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16040845455) (lf 1040507) (lf 1080959576134516782)) (node (node (lf 1450033) (lf 140750240399398) (lf 1450033) (lf 1450033)) (lf 14564376728) (lf 3227943) (lf 138552156831802)))) (node (node (node (node (lf 1335435) (lf 1144052856300486714) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 1153049060304551992) (lf 12282388627) (lf 12282388627)) (lf 139652943790294) (lf 3350935)) (node (node (lf 3288473613) (lf 1022407285298987028) (lf 3288473613) (lf 3288473613)) (lf 11585104749883086422042) (lf 1958059) (lf 1144009971924451374)) (node (node (lf 12684894363) (lf 720658413281001486) (lf 12684894363) (lf 12684894363)) (lf 5436416069) (lf 2007267) (lf 1080990363466727526)) (node (node (lf 12416589993) (lf 792723705108496420) (lf 12416589993) (lf 12416589993)) (lf 14698569923) (lf 141304358887647) (lf 138552156782644))) (node (node (node (lf 188423) (lf 126457528385638) (lf 188423) (lf 188423)) (node (lf 6936804533563976614036) (lf 1153040265016705092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 107598678076773038304280612) (lf 3539297)) (node (node (lf 10134659219) (lf 124807858618438) (lf 10134659219) (lf 10134659219)) (lf 16980091061) (lf 2072813) (lf 1026920779524898870)) (node (node (lf 157236471218198) (lf 140750240202766) (lf 157236471218198) (lf 157236471218198)) (lf 1663051) (lf 8121131061) (lf 981883686490636334)) (node (node (lf 11476967565) (lf 140749837697080) (lf 11476967565) (lf 11476967565)) (lf 103367511432038939215151174) (lf 3514795) (lf 981886985562439734))) (node (node (node (lf 1253521) (lf 1035953273251348580) (lf 1253521) (lf 1253521)) (lf 135802102669463) (lf 135805189808295) (lf 3539315)) (node (node (lf 84023517546404981246148614) (lf 1022424879901212728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 21475295280) (lf 2089199) (lf 138550948454458)) (node (node (lf 15369412773) (lf 1153018271562596372) (lf 15369412773) (lf 15369412773)) (lf 1062962225558880396) (lf 7986667575) (lf 963865985822670894)) (node (node (lf 11142328842871013457934) (lf 1044953871544025176) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 9076798002144061571270) (lf 3195157) (lf 8855473083357955145782))) (node (node (node (lf 7453250302387237781643) (lf 1144039658134372452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8120639541) (lf 1049465172316979368) (lf 3473791)) (node (node (lf 14563877015) (lf 140752723673156) (lf 14563877015) (lf 14563877015)) (lf 1026932878649892996) (lf 141303419314385) (lf 117656670634070)) (node (node (lf 8486322024707295297670) (lf 1153018271696814102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1071978771065159822) (lf 2056411) (lf 6863008549512073887796)) (node (node (lf 11216124826914795094032) (lf 140750240481328) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 122610245066907) (lf 3391797) (lf 1135024766324490298))))) (node (node (node (node (node (lf 155659) (lf 138553096355898) (lf 155659) (lf 155659)) (node (lf 16174686353) (lf 1153040263674527792) (lf 16174686353) (lf 16174686353)) (lf 1126020317460381850) (lf 3424567)) (node (node (lf 1187981) (lf 138553901121638) (lf 1187981) (lf 1187981)) (lf 101717107974297) (lf 909411) (lf 819750798753185838)) (node (node (lf 14563942553) (lf 140752723837016) (lf 14563942553) (lf 14563942553)) (lf 14430052551) (lf 9445818464107210014896) (lf 16913219717)) (node (node (lf 7046766631) (lf 1153040261929697302) (lf 7046766631) (lf 7046766631)) (lf 1513271052884049936) (lf 9445872513900345131196) (lf 9371765743541136310324))) (node (node (node (lf 7158066364012550996100) (lf 117661435363414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286613) (lf 1153035866433257532) (lf 33538930286613) (lf 33538930286613)) (lf 193520355442768) (lf 3547567)) (node (node (lf 11879456911) (lf 140752723279892) (lf 11879456911) (lf 11879456911)) (lf 9224218816401005428890) (lf 9224444023323630321834) (lf 112162266734644)) (node (node (lf 12684894349) (lf 104464343220238) (lf 12684894349) (lf 12684894349)) (lf 13490512069) (lf 2023603) (lf 1144040758250029158)) (node (node (lf 1433771) (lf 140748629737510) (lf 1433771) (lf 1433771)) (lf 679957) (lf 9445881521099734106302) (lf 119858848006196))) (node (node (node (lf 1368199) (lf 139651667968120) (lf 1368199) (lf 1368199)) (node (lf 9002857885867424645268) (lf 1153049062854688862) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 134705543946405) (lf 3457383)) (node (node (lf 14161207443) (lf 1022420480512458788) (lf 14161207443) (lf 14161207443)) (lf 140200551866543) (lf 7584210991) (lf 100064618807350)) (node (node (lf 8338730055520019054755) (lf 8560262105793049591822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663171) (lf 16980549813) (lf 8486322024702932336686)) (node (node (lf 12684927117) (lf 140750106132540) (lf 12684927117) (lf 12684927117)) (lf 122610110881991) (lf 3227913) (lf 1080976072969682998))) (node (node (node (lf 1646761) (lf 138554573013104) (lf 1646761) (lf 1646761)) (lf 135801968320663) (lf 1908841) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 124807321976892) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 13624729795) (lf 13577312605488510992464) (lf 125358016864356)) (node (node (lf 88859811120682653817520134) (lf 140750240251924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14966988999) (lf 16577781943) (lf 8486529190285791756334)) (node (node (lf 131403519221927) (lf 1153018272636338212) (lf 131403519221927) (lf 131403519221927)) (lf 9076798001593970114710) (lf 3490079) (lf 138550679896118)))) (node (node (node (node (lf 1204357) (lf 1035930176930496570) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 7969840217733447778360) (lf 3959873587) (lf 3959873587)) (lf 778327) (lf 3359035)) (node (node (lf 9961448974183116652550) (lf 1144046255204139120) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 833265998702641304) (lf 1958125) (lf 1080959577006932014)) (node (node (lf 14698111123) (lf 1153003977374351372) (lf 14698111123) (lf 14698111123)) (lf 127008023044291) (lf 9445818463007429755056) (lf 1080989263820882020)) (node (node (lf 11342766245) (lf 140748227035162) (lf 11342766245) (lf 11342766245)) (lf 16174948497) (lf 2089087) (lf 1135009372758818868))) (node (node (node (lf 303109) (lf 126458468597862) (lf 303109) (lf 303109)) (node (lf 93091568025198314593337364) (lf 140751448555600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876195) (lf 3424597)) (node (node (lf 14026940557) (lf 140752723296278) (lf 14026940557) (lf 14026940557)) (lf 12685107381) (lf 16980517101) (lf 1080962875541815348)) (node (node (lf 103364831690892) (lf 140748226936846) (lf 103364831690892) (lf 103364831690892)) (lf 14027399365) (lf 1859795) (lf 1144046255808168048)) (node (node (lf 11745452195) (lf 972874287273410608) (lf 11745452195) (lf 11745452195)) (lf 565269) (lf 141304291885296) (lf 8855473082258443518004))) (node (node (node (lf 1253511) (lf 1035945570093285462) (lf 1253511) (lf 1253511)) (lf 11437512781245968695318) (lf 9003074083391570215076) (lf 3408241)) (node (node (lf 1220629) (lf 1022424878693253158) (lf 1220629) (lf 1220629)) (lf 139650796044470) (lf 16175194343) (lf 1144014369970962486)) (node (node (lf 88255274414891845003001860) (lf 738678309751390228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14698504331) (lf 8121147495) (lf 1135009372356165678)) (node (node (lf 1062946280492531852) (lf 17181425824) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 135804250415255) (lf 3178765) (lf 1135024766056054838))) (node (node (node (lf 9597722763) (lf 8855473108646722584676) (lf 9597722763) (lf 9597722763)) (lf 9076626847213796245654) (lf 66528037642341) (lf 3187075)) (node (node (lf 1677910037) (lf 127558584090728) (lf 1677910037) (lf 1677910037)) (lf 1613893) (lf 132507192074449) (lf 13691314296)) (node (node (lf 127005338427555) (lf 792721505414152214) (lf 127005338427555) (lf 127005338427555)) (lf 13624729743) (lf 13872496543863466164280) (lf 8855473078959908634670)) (node (node (lf 8781505959783715651750) (lf 7969822193439333613606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 991321) (lf 3260709) (lf 119860459159610)))) (node (node (node (node (lf 1335431) (lf 1135039059975864378) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 7969876246530466807864) (lf 12148170899) (lf 12148170899)) (lf 140202699612375) (lf 3522875)) (node (node (lf 1140973581) (lf 1022424877082640398) (lf 1140973581) (lf 1140973581)) (lf 33539064487963) (lf 1941675) (lf 138550143131694)) (node (node (lf 981886983751221386) (lf 140750240186380) (lf 981886983751221386) (lf 981886983751221386)) (lf 4899528773) (lf 111830139851395718072385586) (lf 138553767026788)) (node (node (lf 11879653541) (lf 972881983452151834) (lf 11879653541) (lf 11879653541)) (lf 14698602707) (lf 1720444884832075870) (lf 1035940076561678388))) (node (node (node (lf 1351813) (lf 139652608131198) (lf 1351813) (lf 1351813)) (node (lf 134702591025317) (lf 140752388079710) (lf 134702591025317) (lf 134702591025317)) (lf 1876069) (lf 3440993)) (node (node (lf 1204243) (lf 124806919094328) (lf 1204243) (lf 1204243)) (lf 16980091067) (lf 15906676941) (lf 138550545801268)) (node (node (lf 6375563287) (lf 1153022669206519822) (lf 6375563287) (lf 6375563287)) (lf 15638077641) (lf 2007157) (lf 139647037456504)) (node (node (lf 12550758539) (lf 104465953980472) (lf 12550758539) (lf 12550758539)) (lf 52232775721031) (lf 17249059056) (lf 138550545678388))) (node (node (node (lf 1253509) (lf 138552827379798) (lf 1253509) (lf 1253509)) (lf 105015777091735) (lf 131407277777063) (lf 3359091)) (node (node (lf 810731505810817156) (lf 846777891659677752) (lf 810731505810817156) (lf 810731505810817156)) (lf 175925887434800) (lf 17114718439) (lf 1080966174076698682)) (node (node (lf 15369281699) (lf 999887088139354132) (lf 15369281699) (lf 15369281699)) (lf 936861435992506508) (lf 8523800663) (lf 112161863958574)) (node (node (lf 1433647) (lf 999913477223727184) (lf 1433647) (lf 1433647)) (lf 135804653068487) (lf 3326221) (lf 1144034164334379062))) (node (node (node (lf 13624270987) (lf 1135039062794436708) (lf 13624270987) (lf 13624270987)) (lf 3825655861) (lf 1080992019110461640) (lf 3383707)) (node (node (lf 10268893333) (lf 1022435875822960708) (lf 10268893333) (lf 10268893333)) (lf 8412634141899923931268) (lf 132507057856721) (lf 139651668041854)) (node (node (lf 8486285992611741450374) (lf 999887088273571862) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1071978771065159878) (lf 1007675) (lf 1135039059170557998)) (node (node (lf 7583703087) (lf 1153040263003439142) (lf 7583703087) (lf 7583703087)) (lf 119311374549144) (lf 3309863) (lf 1144026468021420090)))) (node (node (node (node (lf 1597579) (lf 119861130395734) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 1044939579771912252) (lf 12550824099) (lf 12550824099)) (lf 778329) (lf 3375425)) (node (node (lf 5435957261) (lf 1022418280415428628) (lf 5435957261) (lf 5435957261)) (lf 105015911276699) (lf 1859787) (lf 819754097153851444)) (node (node (lf 10403094669) (lf 1153003977508569102) (lf 10403094669) (lf 10403094669)) (lf 7047028805) (lf 2007251) (lf 126452763656294)) (node (node (lf 15637815465) (lf 828752502127525924) (lf 15637815465) (lf 15637815465)) (lf 14698569875) (lf 141304358887615) (lf 1135024765921837108))) (node (node (node (lf 319495) (lf 138553901809766) (lf 319495) (lf 319495)) (node (lf 9002857885867424759972) (lf 1153040265822011472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 10403094675) (lf 127558583844968) (lf 10403094675) (lf 10403094675)) (lf 16980091061) (lf 1941709) (lf 1035927978913873974)) (node (node (lf 10805772432) (lf 1153029266276384782) (lf 10805772432) (lf 10805772432)) (lf 1679563) (lf 958565) (lf 1135006073821233198)) (node (node (lf 12685025445) (lf 104466222415932) (lf 12685025445) (lf 12685025445)) (lf 103367511432038939215151126) (lf 3547567) (lf 8486340043499488362550))) (node (node (node (lf 1384593) (lf 138553767706724) (lf 1384593) (lf 1384593)) (lf 105015642841239) (lf 9076870068535266394310) (lf 3252619)) (node (node (lf 118209782161559) (lf 972878681226281016) (lf 118209782161559) (lf 118209782161559)) (lf 4765294659) (lf 17114718383) (lf 1144016568860000314)) (node (node (lf 8412526037914533249156) (lf 7231952420594004721684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1062963875027648652) (lf 17114783975) (lf 1135024765519183918)) (node (node (lf 97318524510375) (lf 140751985180760) (lf 97318524510375) (lf 97318524510375)) (lf 8191327264458147414166) (lf 3227925) (lf 1135033562149208118))) (node (node (node (lf 1206973497100812292) (lf 1144052859119059044) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 8120639529) (lf 1080992019110232232) (lf 3506559)) (node (node (lf 10805780629) (lf 972886377807675462) (lf 10805780629) (lf 10805780629)) (lf 1630279) (lf 141303419314353) (lf 138552827486294)) (node (node (lf 1384489) (lf 1153024868766679062) (lf 1384489) (lf 1384489)) (lf 1071978771065127054) (lf 2056379) (lf 918834391621746740)) (node (node (lf 11879702697) (lf 1153029268558086192) (lf 11879702697) (lf 11879702697)) (lf 122610245001371) (lf 3424565) (lf 9371909862027747311674))))) (node (node (node (node (node (lf 286731) (lf 1144034164602814522) (lf 286731) (lf 286731)) (node (lf 1080961229026295952) (lf 1153043562209460272) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9224371956382669815962) (lf 3473719)) (node (node (lf 13758505101) (lf 1144040757646000230) (lf 13758505101) (lf 13758505101)) (lf 833265998702641304) (lf 909355) (lf 837765197128482862)) (node (node (lf 14564139161) (lf 140753059471464) (lf 14564139161) (lf 14564139161)) (lf 127008023060679) (lf 8892402629997261095088) (lf 16913219719)) (node (node (lf 3825541157) (lf 104464343318554) (lf 3825541157) (lf 3825541157)) (lf 14027432137) (lf 1153060609606975676) (lf 918836590645035060))) (node (node (node (lf 1089541) (lf 138552828067926) (lf 1089541) (lf 1089541)) (node (lf 31339638464533) (lf 1153040264479834172) (lf 31339638464533) (lf 31339638464533)) (lf 1859683) (lf 3162439)) (node (node (lf 14026940559) (lf 1022420479572934678) (lf 14026940559) (lf 14026940559)) (lf 1548349) (lf 1941613) (lf 119858848112692)) (node (node (lf 846764701211852940) (lf 972865489972428814) (lf 846764701211852940) (lf 846764701211852940)) (lf 14027399367) (lf 2056419) (lf 131950321795184)) (node (node (lf 1400995) (lf 828759099197292592) (lf 1400995) (lf 1400995)) (lf 729157) (lf 9445881521099197104318) (lf 138553096306740))) (node (node (node (lf 1630343) (lf 139654889832574) (lf 1630343) (lf 1630343)) (lf 1499191) (lf 9003074085041039229124) (lf 3391851)) (node (node (lf 12013756563) (lf 1022424878559035428) (lf 12013756563) (lf 12013756563)) (lf 140200551833775) (lf 8523735143) (lf 138550680002614)) (node (node (lf 1351717) (lf 1153040261392826382) (lf 1351717) (lf 1351717)) (lf 1794251) (lf 16443547829) (lf 819750797746552878)) (node (node (lf 15906152589) (lf 114361961283664) (lf 15906152589) (lf 15906152589)) (lf 135804653084887) (lf 3260681) (lf 112162400829494))) (node (node (node (lf 7379454317793767374980) (lf 16913219704) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 7010591510958326464662) (lf 62129454243941) (lf 3473785)) (node (node (lf 963870386017198214) (lf 1022424880169648188) (lf 963870386017198214) (lf 963870386017198214)) (lf 14161600707) (lf 13577312605488510992432) (lf 126457528508518)) (node (node (lf 88859811120685952419553286) (lf 8560262109091584475156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14027382927) (lf 16577650871) (lf 8855464071760653877294)) (node (node (lf 105015240155279) (lf 1153022670682914852) (lf 105015240155279) (lf 105015240155279)) (lf 729175) (lf 3178789) (lf 1144014369366933558)))) (node (node (node (node (lf 1335429) (lf 1135033562417643578) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 1153024871048380472) (lf 12282405043) (lf 12282405043)) (lf 1040479) (lf 3391803)) (node (node (lf 11745239183) (lf 1144052859924365424) (lf 11745239183) (lf 11745239183)) (lf 101717040758936) (lf 1941731) (lf 1080959577141149742)) (node (node (lf 12550627467) (lf 140748226920460) (lf 12550627467) (lf 12550627467)) (lf 15503909063) (lf 958515) (lf 125353252028516)) (node (node (lf 11879653543) (lf 1153018271965249562) (lf 11879653543) (lf 11879653543)) (lf 1080978823225868432) (lf 14093884496544902529118) (lf 963882482523619380))) (node (node (node (lf 565253) (lf 131956026736752) (lf 565253) (lf 565253)) (node (lf 101716973740181) (lf 999917877283504216) (lf 101716973740181) (lf 101716973740181)) (lf 1892579) (lf 3359063)) (node (node (lf 11879587985) (lf 1022424877887946778) (lf 11879587985) (lf 11879587985)) (lf 12685107381) (lf 16175177933) (lf 98964972961844)) (node (node (lf 103364428988556) (lf 1153011674090078222) (lf 103364428988556) (lf 103364428988556)) (lf 14564270277) (lf 1859763) (lf 16912523384)) (node (node (lf 12550791339) (lf 999895885037682736) (lf 12550791339) (lf 12550791339)) (lf 958485) (lf 141304291885296) (lf 1135033562014990388))) (node (node (node (lf 1384583) (lf 1135033564296691798) (lf 1384583) (lf 1384583)) (lf 105015777091763) (lf 57731273252903) (lf 3441009)) (node (node (lf 10182836929063844724740) (lf 140752723427366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 139650796044462) (lf 17114734831) (lf 112162669387834)) (node (node (lf 11342749859) (lf 792721505279934484) (lf 11342749859) (lf 11342749859)) (lf 114912724082829) (lf 8121147479) (lf 9371783754641110941742)) (node (node (lf 1062952877965000844) (lf 140750643003460) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 122609976631495) (lf 3195149) (lf 1026940574022533174))) (node (node (node (lf 10403029131) (lf 1135033565236215908) (lf 10403029131) (lf 10403029131)) (lf 9076653869361651826838) (lf 66527500738633) (lf 3219847)) (node (node (lf 3825410069) (lf 17181925566) (lf 3825410069) (lf 3825410069)) (lf 6778593349) (lf 141303419363537) (lf 16913105029)) (node (node (lf 127005875298467) (lf 828750302433181718) (lf 127005875298467) (lf 127005875298467)) (lf 14966939791) (lf 13872496543863466033208) (lf 1035923579860729902)) (node (node (lf 8781442908838841073806) (lf 1153022670817132582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564376776) (lf 3162407) (lf 1035940076964331578)))) (node (node (node (node (lf 1597575) (lf 138550948331578) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 1153029269094957112) (lf 12550856883) (lf 12550856883)) (lf 17114587355) (lf 3244349)) (node (node (lf 3288473615) (lf 140752723230734) (lf 3288473615) (lf 3288473615)) (lf 11585104750433446281258) (lf 1958115) (lf 138550143148078)) (node (node (lf 10805797013) (lf 1153040261258608652) (lf 10805797013) (lf 10805797013)) (lf 5436416071) (lf 2023669) (lf 1144039658738401380)) (node (node (lf 12416524453) (lf 140750240301082) (lf 12416524453) (lf 12416524453)) (lf 14430134467) (lf 141304358953183) (lf 1080976072835465268))) (node (node (node (lf 1613957) (lf 138553767592036) (lf 1613957) (lf 1613957)) (node (lf 134702591025301) (lf 140753059168360) (lf 134702591025301) (lf 134702591025301)) (lf 57731139018789) (lf 3490145)) (node (node (lf 1543675923) (lf 124807187529788) (lf 1543675923) (lf 1543675923)) (lf 16980091067) (lf 1941733) (lf 1144013270325116980)) (node (node (lf 6375563279) (lf 1153024868229808142) (lf 6375563279) (lf 6375563279)) (lf 15638143177) (lf 8121131109) (lf 139654889250942)) (node (node (lf 11879669925) (lf 972878685319921720) (lf 11879669925) (lf 11879669925)) (lf 48934106488855) (lf 17249042672) (lf 1144013269855305780))) (node (node (node (lf 1384581) (lf 1144031961552978006) (lf 1384581) (lf 1384581)) (lf 135802505339063) (lf 135805324288199) (lf 3391859)) (node (node (lf 1237015) (lf 1022420481854636088) (lf 1237015) (lf 1237015)) (lf 21475328056) (lf 1958119) (lf 102263507845178)) (node (node (lf 12148088997) (lf 140748226986004) (lf 12148088997) (lf 12148088997)) (lf 8707800064226900869260) (lf 8523800631) (lf 138552156733486)) (node (node (lf 26941189316623) (lf 140751448309840) (lf 26941189316623) (lf 26941189316623)) (lf 122609976533143) (lf 3162383) (lf 8855464076158700388406))) (node (node (node (lf 11476885643) (lf 9372026978707803340900) (lf 11476885643) (lf 11476885643)) (lf 66524279136309) (lf 1080992019110461608) (lf 3408255)) (node (node (lf 10805780631) (lf 1022439174357893188) (lf 10805780631) (lf 10805780631)) (lf 1026930679425286276) (lf 141303419347153) (lf 1080981567239487574)) (node (node (lf 8486322021408760414342) (lf 1044923084547358742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 999913480043151502) (lf 2072827) (lf 138550143025198)) (node (node (lf 7583703081) (lf 1153022671488221232) (lf 7583703081) (lf 7583703081)) (lf 119311374549144) (lf 3457327) (lf 8486466146488078221370)))) (node (node (node (node (lf 1335443) (lf 1026938376475672662) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 140750240579644) (lf 12550824083) (lf 12550824083)) (lf 778321) (lf 3408193)) (node (node (lf 5436219409) (lf 1022420479438716948) (lf 5436219409) (lf 5436219409)) (lf 9224227824150620029098) (lf 1859755) (lf 837768495663366196)) (node (node (lf 12684845197) (lf 720660612304289806) (lf 12684845197) (lf 12684845197)) (lf 5973352521) (lf 2007219) (lf 138553901228134)) (node (node (lf 15637881001) (lf 846766900637040676) (lf 15637881001) (lf 15637881001)) (lf 981902380672499858) (lf 141304358756543) (lf 9371909858729212428340))) (node (node (node (lf 581639) (lf 131955086524528) (lf 581639) (lf 581639)) (node (lf 9002857885867424759956) (lf 1153043564356943952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 134705812644037) (lf 3391845)) (node (node (lf 14161191059) (lf 17181728928) (lf 14161191059) (lf 14161191059)) (lf 2072765) (lf 1957999) (lf 1080963975053443126)) (node (node (lf 2617548835) (lf 1153030365788028942) (lf 2617548835) (lf 2617548835)) (lf 13758980291) (lf 7852564533) (lf 9371756733043346669614)) (node (node (lf 11879620749) (lf 936852087324147772) (lf 11879620749) (lf 11879620749)) (lf 122610110882003) (lf 3383707) (lf 1135009372893036598))) (node (node (node (lf 1646737) (lf 1080990369036763238) (lf 1646737) (lf 1646737)) (lf 100617327796375) (lf 9076870068535266394278) (lf 3375481)) (node (node (lf 118209782145171) (lf 140749837197368) (lf 118209782145171) (lf 118209782145171)) (lf 13356277955) (lf 1958063) (lf 117661435486294)) (node (node (lf 1368103) (lf 7969822183543728963604) (lf 1368103) (lf 1368103)) (lf 14027415751) (lf 17114783959) (lf 1026940573485662254)) (node (node (lf 105015240155307) (lf 1044957170078908510) (lf 105015240155307) (lf 105015240155307)) (lf 9076798002144061571222) (lf 3277077) (lf 1080963974181027894))) (node (node (node (lf 147335631970308) (lf 1080990362460094566) (lf 147335631970308) (lf 147335631970308)) (lf 8120639513) (lf 1080992018976014504) (lf 3539327)) (node (node (lf 12416393365) (lf 1044959922079203408) (lf 12416393365) (lf 12416393365)) (lf 56630687899719) (lf 132506789224625) (lf 138552827502678)) (node (node (lf 2751782949) (lf 972881983183716374) (lf 2751782949) (lf 2751782949)) (lf 1071978770662473870) (lf 141304224719037) (lf 981884786404933684)) (node (node (lf 11879702673) (lf 1153030368069730352) (lf 11879702673) (lf 11879702673)) (lf 1126021967331868874) (lf 3473717) (lf 1026940574290968634))))) (node (node (node (node (node (lf 286739) (lf 1135032462905999418) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 1153049059767681072) (lf 3691421747) (lf 3691421747)) (lf 1826911) (lf 3178809)) (node (node (lf 1679501) (lf 1144052859253276774) (lf 1679501) (lf 1679501)) (lf 101717040857256) (lf 811051) (lf 119858445475886)) (node (node (lf 1269787) (lf 140754334580840) (lf 1269787) (lf 1269787)) (lf 14430036163) (lf 9445818464107209818288) (lf 139652607565950)) (node (node (lf 3825606697) (lf 972865490777735194) (lf 3825606697) (lf 3825606697)) (lf 16174948557) (lf 1153060609606910140) (lf 981886985428222004))) (node (node (node (lf 106501) (lf 1144031966787518550) (lf 106501) (lf 106501)) (node (lf 33538661720085) (lf 1153043563014766652) (lf 33538661720085) (lf 33538661720085)) (lf 827491) (lf 3342663)) (node (node (lf 10805715085) (lf 124807321665558) (lf 10805715085) (lf 10805715085)) (lf 4094124085) (lf 7584194661) (lf 119858848129076)) (node (node (lf 87971266199692) (lf 999887087736700942) (lf 87971266199692) (lf 87971266199692)) (lf 14564270279) (lf 2056403) (lf 131950456012912)) (node (node (lf 1532075) (lf 104465417109552) (lf 1532075) (lf 1532075)) (lf 729109) (lf 9408965512754617893054) (lf 1144034164200161332))) (node (node (node (lf 79791760605869320014184452) (lf 138553096585302) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 31339772698647) (lf 9003074085041039229092) (lf 3285391)) (node (node (lf 14161240211) (lf 1022420480646676518) (lf 14161240211) (lf 14161240211)) (lf 105015844192430) (lf 7449927727) (lf 138550680018998)) (node (node (lf 10773132748219717271556) (lf 1153043559927758862) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1663115) (lf 2023543) (lf 1135007173332877358)) (node (node (lf 846773498378748044) (lf 118760007794776) (lf 846773498378748044) (lf 846773498378748044)) (lf 122610110881943) (lf 3293449) (lf 138552156799030))) (node (node (node (lf 1006739467) (lf 139652607492216) (lf 1006739467) (lf 1006739467)) (lf 9076653869361651925158) (lf 66527500755045) (lf 3506553)) (node (node (lf 963870385950048390) (lf 140754334220348) (lf 963870385950048390) (lf 963870385950048390)) (lf 14161633475) (lf 13577312605488242360368) (lf 131955086647408)) (node (node (lf 100617059377319) (lf 1153040261795479572) (lf 100617059377319) (lf 100617059377319)) (lf 14966988943) (lf 66527500640313) (lf 1026916380605972526)) (node (node (lf 131404458762415) (lf 1153024869706203172) (lf 131404458762415) (lf 131404458762415)) (lf 8120901719) (lf 3195173) (lf 1144052856032051254)))) (node (node (node (node (lf 1138823) (lf 9371981919621785370682) (lf 1138823) (lf 1138823)) (node (lf 12550840499) (lf 972881985465417784) (lf 12550840499) (lf 12550840499)) (lf 8523604055) (lf 3440955)) (node (node (lf 783705509597364358) (lf 139654889193592) (lf 783705509597364358) (lf 783705509597364358)) (lf 101716906541208) (lf 2056429) (lf 95666438078510)) (node (node (lf 14698111115) (lf 1153018271025725452) (lf 14698111115) (lf 14698111115)) (lf 8486466154191170060422) (lf 974947) (lf 125352379449351)) (node (node (lf 12416524455) (lf 7969840201240773361690) (lf 12416524455) (lf 12416524455)) (lf 1728595) (lf 1720444884832141422) (lf 119860459110452))) (node (node (node (lf 1155205) (lf 14631403640) (lf 1155205) (lf 1155205)) (node (lf 103916265447589) (lf 1044953873557291096) (lf 103916265447589) (lf 103916265447589)) (lf 1859779) (lf 3424599)) (node (node (lf 14027071633) (lf 124805711134758) (lf 14027071633) (lf 14027071633)) (lf 139100906021045) (lf 1974509) (lf 98964099989511)) (node (node (lf 103364831641740) (lf 1153012773601722382) (lf 103364831641740) (lf 103364831641740)) (lf 15638012101) (lf 1728691) (lf 16912539768)) (node (node (lf 11745452171) (lf 140749300826160) (lf 11745452171) (lf 11745452171)) (lf 12544308436063285182484) (lf 17249059068) (lf 1080962874669400116))) (node (node (node (lf 1646727) (lf 1080981566367072342) (lf 1646727) (lf 1646727)) (lf 101717107957911) (lf 108203214782563847118798918) (lf 3457393)) (node (node (lf 12147925139) (lf 1022424879364341808) (lf 12147925139) (lf 12147925139)) (lf 139650796011694) (lf 1974511) (lf 963872583764852794)) (node (node (lf 99517145063587) (lf 828750302298963988) (lf 99517145063587) (lf 99517145063587)) (lf 130306155323533) (lf 8121147447) (lf 963882482120966190)) (node (node (lf 1062952877562298508) (lf 140750777221190) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 122609976631447) (lf 3244301) (lf 1080983769551077430))) (node (node (node (lf 10403045515) (lf 9371981942711529554020) (lf 10403045515) (lf 10403045515)) (lf 9076653868811560468630) (lf 132506789404901) (lf 3416479)) (node (node (lf 5972893717) (lf 1022425980218163268) (lf 5972893717) (lf 5972893717)) (lf 125907840311491) (lf 141303419363505) (lf 16913105031)) (node (node (lf 127005875364007) (lf 104464343285782) (lf 127005875364007) (lf 127005875364007)) (lf 14966907023) (lf 13872496542763149099064) (lf 1135033561612337198)) (node (node (lf 8781505959233624260750) (lf 1153024869840420902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311374549144) (lf 3211559) (lf 112162669264954)))) (node (node (node (node (lf 1204363) (lf 1144016568390189114) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 1153040264211398712) (lf 12282388643) (lf 12282388643)) (lf 17114587351) (lf 3277117)) (node (node (lf 5435957263) (lf 140754333843470) (lf 5435957263) (lf 5435957263)) (lf 11585104750433446281242) (lf 1958091) (lf 1144009971790233646)) (node (node (lf 10805797005) (lf 1153002877996924942) (lf 10805797005) (lf 10805797005)) (lf 7047028807) (lf 2056437) (lf 1080990363332509798)) (node (node (lf 15637749925) (lf 1153040262198132762) (lf 15637749925) (lf 15637749925)) (lf 14430134419) (lf 141304358953151) (lf 112162266611764))) (node (node (node (lf 122887) (lf 1080990368097239142) (lf 122887) (lf 122887)) (node (lf 134702322458773) (lf 8560262135479863541828) (lf 134702322458773) (lf 134702322458773)) (lf 107598678076773038304280644) (lf 3514795)) (node (node (lf 1812111379) (lf 124807724400708) (lf 1812111379) (lf 1812111379)) (lf 1548469) (lf 16980484301) (lf 1144013270459334708)) (node (node (lf 6375530511) (lf 972881982646845454) (lf 6375530511) (lf 6375530511)) (lf 8560262142083443769540) (lf 991349) (lf 139654889267326)) (node (node (lf 11879669901) (lf 999900283084193848) (lf 11879669901) (lf 11879669901)) (lf 52232641372183) (lf 3416479) (lf 1144052855897833524))) (node (node (node (lf 1646725) (lf 1144052858179534934) (lf 1646725) (lf 1646725)) (lf 101717107859607) (lf 128108608413863) (lf 3424627)) (node (node (lf 5838921751) (lf 124807321944120) (lf 5838921751) (lf 5838921751)) (lf 21475328048) (lf 16040911023) (lf 138550948438074)) (node (node (lf 125906229469349) (lf 1153011674492731412) (lf 125906229469349) (lf 125906229469349)) (lf 1062963875027697804) (lf 7986798647) (lf 8486466139891008454702)) (node (node (lf 11142328842871013457958) (lf 999917875270238296) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 135804116066455) (lf 3178773) (lf 1135032462637563958))) (node (node (node (lf 13624369291) (lf 138553766903908) (lf 13624369291) (lf 13624369291)) (lf 8120639543) (lf 8855486620552901755048) (lf 3441023)) (node (node (lf 12416393367) (lf 1044959921273897028) (lf 12416393367) (lf 12416393367)) (lf 1026932878448541828) (lf 132507057660081) (lf 1080981567373705302)) (node (node (lf 8486322024707362447494) (lf 140748227002390) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1071971074081079438) (lf 2089211) (lf 1144052855495180334)) (node (node (lf 7583703057) (lf 1153024870511509552) (lf 7583703057) (lf 7583703057)) (lf 14564262040) (lf 3309873) (lf 8855401027962940342330)))) (node (node (node (node (lf 1597587) (lf 1035945575730430038) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1153029269363392572) (lf 1482805) (lf 1482805)) (lf 6376071249) (lf 3440961)) (node (node (lf 9731956877) (lf 1022424877485293588) (lf 9731956877) (lf 9731956877)) (lf 9224227824150620029082) (lf 2056363) (lf 837768495797583924)) (node (node (lf 10805747853) (lf 792721504877281294) (lf 10805747853) (lf 10805747853)) (lf 7047094345) (lf 2023651) (lf 138553901244518)) (node (node (lf 1400875) (lf 140748495519780) (lf 1400875) (lf 1400875)) (lf 5973368853) (lf 140204310257855) (lf 1026940573888315444))) (node (node (node (lf 1171591) (lf 138554572898416) (lf 1171591) (lf 1171591)) (node (lf 9002839869819446395028) (lf 1153043564893814872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 134705812644005) (lf 3457381)) (node (node (lf 10403111059) (lf 17181925536) (lf 10403111059) (lf 10403111059)) (lf 105015911309487) (lf 7584211047) (lf 1080963975187660854)) (node (node (lf 11208532131) (lf 1153035863346249742) (lf 11208532131) (lf 11208532131)) (lf 14698520779) (lf 958517) (lf 7896026214343152943150)) (node (node (lf 15906250917) (lf 972880884343177276) (lf 15906250917) (lf 15906250917)) (lf 119311441748167) (lf 3178761) (lf 963882482657837110))) (node (node (node (lf 1384601) (lf 138553901924454) (lf 1384601) (lf 1384601)) (lf 105015642742935) (lf 8781695141208057757862) (lf 3408249)) (node (node (lf 819738705199775878) (lf 140752723574840) (lf 819738705199775878) (lf 819738705199775878)) (lf 13624713411) (lf 1974385) (lf 14631403653)) (node (node (lf 56628540203047) (lf 1153022669609173012) (lf 56628540203047) (lf 56628540203047)) (lf 14966989003) (lf 17114783927) (lf 1080983769014206510)) (node (node (lf 105015240155303) (lf 140752387833950) (lf 105015240155303) (lf 105015240155303)) (lf 9076770979996205891734) (lf 3162391) (lf 1135039059707428918))) (node (node (node (lf 1155211) (lf 1135039062928654438) (lf 1155211) (lf 1155211)) (lf 94300641405253634983526424) (lf 909421) (lf 98964972404743)) (node (node (lf 14563877013) (lf 999917871176597592) (lf 14563877013) (lf 14563877013)) (lf 12027664485213765386246) (lf 141303419117745) (lf 126458468032614)) (node (node (lf 3288670247) (lf 140750240268310) (lf 3288670247) (lf 3288670247)) (lf 1712209) (lf 141304224653501) (lf 8855256909476329340980)) (node (node (lf 16174686383) (lf 1153035865627951152) (lf 16174686383) (lf 16174686383)) (lf 1126021967331868826) (lf 3522869) (lf 1035947773545726010))))))
set_option maxRecDepth 524288 in
private def p17729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x299e0c88a6682e3010c0b84173808605ca0bac04302e905e60218178861f011418745a58aee16922d0c5770b41169e2bb85a688eb15dc23a4177808605da200c57908010ffe2bc83fe880b15e420243fd8af20ff2201c579080516162ba8584828710c40a142e9885e0ba2230c42d08c1038602080e081c7010407140e78082039a072c04101c9023e01f808e81a700c406940df8082037a223c42b088d117e216845e88bb10b422e445b885a116a0adc03302b50bce01a82f285e300d417842f7806a0bda17ac03505e90be601a82f8853b15ec14e429f8af60a7a151c57b054511262158448889710ac22545898aea16222c3c5750b0d160e2ba85828b0315d42c04b0980662c2257bc4af15ed2b5e2bc8ad69547010c5514b1987ce15a2039c08f00e201cc2514a1988d209dc50c4b17940e280c2b389f485cb0c3c21782e50a612c5629880c900f12c4e24e81b3036214c41cbc395072e008a03cc49d093601e454b4b11802e0e720edc1dd03b6099a587c03f008607b2586c1a70562045c0e64b0b899e0cec1bc4b09809a004c0ad4b078082010c1374b05899e0e1c2834b03899e0e2c2834b018852131c2ab815f08a12bfe4f38961044a283257ec03100662274461822511a92bee0d381ce94a3294416a4af983422a2a240c1a109012bb6017803315d92bde017803303fe068c0e54af5863a2bae575804695e7011c575807c95db069c5764af189961172577c60b0c352bb615881ce8c7f194431f45c38cb6170c0234ae1808e2b840a34ae583be05ca2efc66b0bbd19b60808ae48cab19bc32a85128bb319b42ec4aeb8b9a1702301c6630c05195e33186570a2517e633785f88bab19ac2ea45cd8cda1732574c2cd04cd2b9e0818ae5815a0192571c0af00c92b862f385c095bf080c03245e98cb617a256ec0a500c92b6e52882d2950b0d145424a598562296256cc21d04360cf2553c57709b62a9a562c5731499190e056813a8b472b142d1462f8cc618ba309c6230c25181630286510c852a2e2b98a8a898b1544262858c95af126c295840295ab0d142514ad389ba128a568c46509c92b3e0cc828e959b0e1c1bb4acb86760d42550c57b14920a8c525821b043a2a82564c4ab0b6517162e28046949315ec25081b10366292222bc45708f12b1e2568500958b148c14e4ac389821632560c4cd0b412afe2578345155d2af626881ea957715742d04a9f8af614bc10d821d153e101255cc1ad09452ad625d8ab4956f069c1588ab5810e0732559c30d14890a862bd82a08c6b2ab425145b98b7218d2558c0bf01cd0fc61f283ba87db0fb403083f087c3159413743db87c214841ed4aaf899e128a556c3470686008a2c7c5710aa213142c74aab885a1354186856108c12aa619d8a94954f0b0c2d14aa5858a168a551c42d086205ca550c34b153f0d24011433d86820cf40114a9d8a622a6e03b82e7018e008a54cc2b30972072254bc42f0862008a2c9c5710b2519265278648952b12ec5374a9389822a462b8858e951f10ac25a8a6e891306840eb428985121222546c087039d2a2e1058294951306841058298950f03e406f4a8587260ff22c6c5710b1917d632885f4950702e406945c58c8e1712229c2190a62030c13441e38086114c0f18172850b00cc0c5813f02b5090e1298284847308e428e82429503083c14e4a7f81be15940704a7d841a09a2522c563148929ee291852f07b10f161de83c50a6129e601880fd00c9299e22b832914cd29de02181a3034a05ca53aca6f094615e40894a73831a062c0e44a7186d229c4187836305ba0d42538c323064a0d42537c57b034e128a533c04314cd29b6021818f00c929ae1fd84a294d30cfc2514a6782ea00841874a6587a60f342984a63808a0ca40324a6193c213844ea4a5f935a16744d74a5d823e048c12045e78cda179a435c18b10d5291e080813a90d7010c09f81748c4b011c17f85bf0cd61892305c6730c1521762b8820b0aaa0a642de858e906f291c2024809841e0902222c42b08890a8614f82a10a3a124c2c447ab8aca14c2338c579067e100a310c575096e0cfc2c4851b08050a4e149887c8b7716ec310463b8af20e4c208834507f918362bc839308220d1420245bd8cea16de337860c8903082414a42938a6e0a4c404848110fe15d42db87ab041e150c31d84930b7a0a8a31dc48110fe15d42d985828b7b044442e45b7910210342a485710b2219c42de865d04f21912240c2b510fd0a4e43f88810a9210342b885910ce216f430d8293054a0aec3d5843b84f20b52149c881081a15242b885910cea16dc306887f0aea0a4c21d8107052e08243d584b90a86162221dc87f0aea21742408589096e20da149c881081a15242b885910cea16dc32a887f0aea10ec083829310ba12042c484910962100c435838f084e144a240c5750a360d14201443b910210342a485710b2219d42db86550c1a19c42de865d0c7621fc2ba843b0b66161221dc5430a821eac4358209084e0fac28982990ada0e8424082210875296e197847a94b3069c1504a57842a0b3a322c3eb0ad90a263378644850f0a2402f828694ab0fa42a68a538a7209e42b64a518c36293e3398670949b15542c84a4b880614bc1514a498806291e1cc839b0045291621684d702de118223ac55f0b4d11ce239806308e9) (ReplayFast.packedGroup 6 0x24344ea8093125628f4102806300be066c0c6819906ca0fd44f089a31372273c42589da8293058c54684df140a05244958135026e262c4bb8ab1017e194407085f180be2dfa0a4c163029224322f4c36109b2128a0a4c0a309be28f41028199031a064c0cd817b02c601f42e789e1133e268c4dc85e90be204f40a44a3d89b607942d24a0582c626ba4fec1030275058e0b18a05147a27f254ac55f0cc5212e1d98567089a212a51eca8d07d928165468a051477040c5a98bc0940b058c51e8421147d27f620e841b1475058e54685a10aee137c05784d90cc6169428f855f02c604ec0308759871a0cec3abc4bb15c9058e05784df13fa07cc3ab87590666058a3acc0af0eb22f0451f813b0202102c39f4759815e018409d4757815e137c3ac838d00c2018c199828d0ead1d6605784df070a1d640b1c16308f51d66057816316a21d5e1f2873f8e7e1d5c50c875893fb02bc4fe8a95071927f6030806306660c94198828d02ee081450389fd14062c5c4f48a05089a0ecc4254a9586762a541634bc182060fd25dfc60b0c37186c16a4bbd815a08140b1c05f027505260a4814708ca09cc0b14bbb862e170a5dcc06304092e1e12280d7170e260a5dbc56309ae05bc22e4bb5892212840e4434f89720d362a1858884db0d341a784a284cb09b42918264876b03bc05a83b501b12ece19d8356976312ec1ac40c5818a14c212cc43f02b5000e066800300f5093e12c824f0a612ebe18883f6975b110417a408b80ce022a5d5c52d0a3e09aa287c50f0a2216f654885bd05292ea60c9815a974f081c1398228974b02b45234ba388820be25d0c62b0ad52e7e2a7854d0f952e762e4865c82cb05fc0b24b9b81fa09025ccc05b00b20a3a5cbc25301ee0a325cac06b011d2e4e030828c972306942514b8f8c5619da5c6ca6f05912e2e09e8146971314741514b8781ea03925c2c4d502da11825c1c13112452e061c88b60852f0824153829696ff01641024b7d8a9216425bcc0d70ab22de22d1c2c30b452dee05f80e096f309cc103824a96ef069c158829c96eb08542984b7389aa1584186845a96e3150c2c146518abe136c3284b6f842e05ca5b6c1a303992dae2a2853096d305641204b67855a0a7a5b2c2770ad92c6e2a28b1a96c72c4c15147e189aa1f825b0c0d707770f9c1dd4b5f81e6037a302c159088d155e2ab815f16021814124429f841e0a7a5aec62b0ad92d6e031805f07ed27c60af89f096b3035c2ac83f187220fc25abc4a103992c9e1058296953b03e407247c9831e05da2d1c4db035a168a3e1c7c3164e1f243e747d58b36165c54e8a6e8f871f543e14b5582060fdc5a9c05d02751f563ea84b7164e1f741f587cf067e10041fe851b072616241f68b1e96a304041464b4f80b20e325a6c20f04792ca61588b28950b03d406f47c988162a143e44b3787222cda5a5c159096a112a3eac5b50fa90abe1578588954304445504b49867e2cfa593cb270b661f525a3c4b9168b0af42c44b43834e0a725a0c20f0a612b2e25d8aca967b14dc1f58b3c954b069c5404a4d82a207223f0c30d06e51f563ea8a4d09aa2a942d087e10fba14dc1f58a3f07da0c342b0845b08c62cf22d0c55b09a61682526ca4d0a361f741f58b270f9e10441a283ed080604441658a30967f12ec0438356967b15242b48b3b8cba293c2c84a4d8fbe29343e14b3988c60bec22d47d9832205c23eac7d5154a1f7459c87d90f912ce63ea8a850f9d2cde1f383b8966b0ad41654b3380e60dda598c5690c5b18b432e4b2f93b6273c1da89768b1b15c4104858d0caa19d2590c4b116412cb6037808e965704141fb4b29834e0a8a593c4150f9d2c9615682a28be7171c2f98160964706b414e4b1b82b208ea3ecc3e907da28fa3eac7cf082a1f843ec87dd154a131433b862b0a960fac29b856908ce2c6c3ea4b218a82111258fc11913ad2c7626d8aba96371f7c579c54109621602572c1a309452a96203840d08161f843e48a8d89b22aea538c4b70b0d0f0e1e183f4949b12dc2c04a4b8aba105c3314837833611da339c0bf01bd19be29b866d87d615a2335c1a10531198e26c85a086eb125c1ba4661804e2bca039c03f00e5196e2bc88368b4715dc2d14659808a29c2329c57b149519462bb8aa4890315cc240464f80862b92323c1990cd9090e07b82428c8312ec546463d8ae2293221bc427086d033601480cc889f10a42274149805605220a5c02b0295051e015814680f7009c03d407d804e01f206cc03901b1022e01b808a82c700ec0b14161807605820b2c03b02c90bfe01e82fe8b2315c42c844518852114231bc66f0c79172633985c88c5b19cc32046238ce618b2300c6730c0117ae32385ea8ba3191c2e845f18cb617c22edc65b0bb517fe31185fe8bc718dc2f146318ca2193a315c6630cc117ee33185fa8c53198c31546198c3218a2313c6190c4d17de31885f68be718c42f945ed8cd617b2289c6590a2517263298512808f172402345c78b8e011a2e0c5c1008d16fe2df8046852b15cc14a42998ae60a6214bc573052d10e62138438950f01045434af1885a2bc2585c38716152c162568b04956f12ec55b4a598af62962542c57915092b062bb8ac0957715dc55d4a7f808229fa0f1c18d03c52a0e0188a829533069c54c4ab180822ac2540c57b1501)) (q (ReplayFast.packedGroup 6 0x300610a8b2297ff0e4c20983fc90bb068442e4bfd8996116a5fdc0f704a6037a062c0c701892bae0338aea97eb017c02d813a95d7024c03d44f3864e01921e1c32702060f0a034c06901362bac5fa41d189e611f20e3c1c7092607423abc1b9094505c600e817102e608643ab42ff888211e216dc2db05fd2fe619782f497ef0ca41874b6b841a2daa16ec2dd06460bc21f7c32d07dd2fd604d807a97e7157420b85a697e306740324bef8206028409d425581720382126c255049a14c25f6c19d051d2eee01e8bba97d7002c008806497d30024007806497cf016402e83f685e70b7c1794235833a11e2116c0d3045a08d42984be3878e2f8a5f2c33101f20f1c1f74bad865e2eb25f1c0f916f5169e26c85a697c30a9c240434f85720d3a5efc0b7044a03325eec021061205ca21fc43f05092f6e07c83c701c12f6602e805b05ea00840ad4bd7879e030c0704bd5817e2a1a0a5c17d027a052a5e9c19d032a111a5e8c235051d2f3e2a1854102b52f36539864f04d205d25cdc06f152d230624e8b9a913701040218baa9133226446088d5044e226a5cdc1cf11860732533c4b90a322d124a4c04f00960fda4a3c105125b0cc41fb40c981922a5a47ec92d11ee0c6447e493f819a001c0a3493d844e2e2a49dc4fb08e5027e04f8b94926700cc01781ce925f01a403d48c3885610c45d4489d81fe0fda44cc8c3113a088444c48c384460894461402d850e2e6c146402b805a00ac462492d863e0c6c478491b827a2b82001c5c30b82173c2ec8002922f00a4016889e9207028c0f28204912f2984272416389c2058a44ac06100c60a3a387c42b085a067423c8061051d10d6215843108691abe19a847889d716742d94459885610c40cb815a88af23e41d4890288a710ac21782f482c707540b1443d840206742814435832a056a1f9c2bd051715042c44263821e042c011425d8982152454842578a8a13aa11bc32908a5038e01c891b007624bc01e893d04ba038c12b893304c615141f9894505160ca41918949046e24ea145c545007624bc01e893d088624ec2298949046f10d449683a9046e245a131c03d127a098c1f9894484c72a0c48b803d127a0ea449d83231506245c12e803d127a0b74145844281c7097401e893d01c60f244a2826308ae245c22c893b05ba110c2a2828b887a0a2c4a4445988ae245c01e893d01c60f241d4894488af098c01e893d01c60f244a2825d007624bc5418237046a15144968933088624ec21a894908a7064422b44358ace10d4387444385ba0bd2131c03d127a038c1e4894507aa251c192841f127d038e01e893d04c6251422180610646038c49d80b90752245a221c263128a00f449e803b125e299c4a480e704ba007c05c89170516151417a83a912750a2e12e803b125e0a2c49985670d5e0ea4112893b125a110c17a4263807a24f407c826287e703e41e48263864e0fca12ec92b01ea00ec497803d127a225c44a825d04c611641ebc38101bd098e01d892f007a24f444b8895150a007c00e80c102ea0f44031830e84bb24ac07a803b125e00f449e8897112a097c131825d04ae114c07083d187a20f5c2984bcb831e05d2541c0f315050a7610d81b105391f6623087d908b52f26225819708892f1e25982ef08952f1625d81ce886f14d421b40a9815202c41aa4bc381422cb227bc4f709e2128a54fc52f153d2f0625081b10366196a5aec63d04ee2d7433b450b867e0ff2284c50b091614225d0c0f501c12dfe1868b7316a60f8c2308a87032200740b840e581ee039254fc40506962a7a5bac39307b12d4e186856107b115a62358568962f15ec5ba4ab18b52160a54ac5f70ad1113e2b4862d089d17ee548848505290e7e2fd862b0cae08ac1cf856c951b15ac530c62b0c9928f610a829c940b11bc265850093c30cbc17c49cf840e17224cfcaef05a5212e2bb855f0eb3083429847578ac614c23a2c13f02e116862d086788e87056425a81c88c6f18dc3254625974219da302c46b087217dc2b5443788d610da2fbc6370cbd17a608185c7815e04ea2d2c213019e08f22d0c63109c913ae25a8604876708940a3438181860304298437b867613743ab435b8916125c1aa435386b612441a94375843606c4151428b81ee063c12b828a83f30ccc1c684f309d6128a0fac37506f5058e2e385f703f105260b189df02c62a342d084df029207d41c089d514c2107c4ed85a508f50e065468a9502c622f40fa857709be0ecc26d875900b20294072838087672a340a481f3152a07d40b185a109be07dc1fa805f020a03e40bb847b137225dc4d189e1048e1d14234874283ef106c4ed41f58292058c0fa89d514c2107c19a89da83eb0c440318061029207dc0fa816306620c9419585e90ca20a344dc89db139e27341d980f1007a0b6c01686248bd30c941998331029207cc0b18a8d0bd20ece4ed83b3139d1cfe0318b928bd31684331806300c2157c146873e8703212c495426d81620e320a4c163151a137c0a489af015209b44ea841f13b60e0410280630b4b017c1f743818ca228f4495899f07ea03e4425426d815222f42bb8381125617a432884db0b4a0774136838d133f0184072884b826e25da2f4c0a90aee08140db806309b209b41c643818aee07040db85e88293058c54685a109be05240488381135e) (ReplayFast.packedGroup 6 0x14f43e687410efa11ac25382790ade2984623453d84ee2d9433286690c6216ec223853d0eba1fae0f982d88a7b09dc2a7853d0c0a1d240a281a70c81111e3cf873908d6111a36fc6df0cb91f061618b228dbf153c4e74447894e311a16fc2df105911162b9820b0a9e2e745b242df8fd616d42bb853707d620a42a084b10f821b7c3c782a7041209e4606875109b620ac2b7865f0bf208a40a2844b088e0b741978a45088a0b7c572482b88c611a45db882a8dbf14dc1f587c10abe1b7c370857712b91f063e0827716ca19a41a785bb190a1e3a414c7eb0b6a20a42358c8f0f820d3c3c782a704f230343a882c5057a286a648c4b90b11323e253846b07d614dc2a7827716ca1814332866909720af40a286310b76311c3a881a3039232360f882d899170834068828304793226269845a95cb12e45338ae4988f07cc6234c87865a0be2642c2a705a9320e153827919032efc5f04859976e216263fc279181931f620b847498f700d4019844a98f3187c16a4c778cd216ec16a4c73814201ca3f5cc730fd52d962a78b648ef309e413b8778965722545954c75924216744d94c738b6a0af40d38a3d14ce12e42bb834f151216245ef851d0b3a166c16182a302121f042518c4b050e09dc639453d83e6130c29e4c7398e607340e785f10326301406f8205015a2482639c083022e046c039895b17aa24821ddc39107751cf615b873c98b31344167446f88de095a585c33b099e12b41b98b0b064631641aa4c718aca2c4a637c2cf16ed30b612b84fb185914462438511052931b60f881ca824f00bc0188126964b083c592431f863e170a635c043008a1182634c4a10395319e0f982d68eff09e413b877e98cb04446154c63827e09aa5bac55d16e931860d18ad498bf02dc066461d88d2152c2b541af835e06ac01142d3854e09e430e82d298830e4c2984c2d856e15145a5825702b22da458d8bd3065e071c0418a788bff035c42b42198432008a2fec537112d17de29b8c40845714dc2fe822b074e0eac2fb856e8bfb14dc2fe85ff0c7e19a421b83a50add2b5626e8ad496d7158c0b7826a963312dc1a648978a9a2c6229ec4a708d6225c29e499f834207cc4cf82949517084461649dd89a6156c22e4975890e0a6230ec54f054e082413c85730c3e18741cf85b7090e2a2a1cfc537073d25760678b6a92b725744ad492993ba24a409b8974985b06946164c5d892212840e74b27977e2c9a61dcc3b0225316e019802f038d17de2fb843688eb136c1628474989f109c2b9820b189d31660428081011d315e1a2840098ab057422e4b6b9696095c5b582e118a90eee2a683ba98ab0cbc1784c53803e044a5b4c54516d105ae0b58af094d312b45344bed81ee2fb2578c56115e1295e52c8a571651284e08d81ce924b25c409b892492db02fc5fd495d874e0eac509495b92b60e944ae4921936e25b409b8920954b0aac5524c3f84ee057c61f4bc180b601641464a9f97822a7c15143ff87fe100429784a10545314623588828c0b129c3024c4f8a9e2e7461a4c4d8c82064c0de820517b202c41a94637894e11ac21b863709c9312e16f82f6989306641464c4789861392600c5f904550afe15f8c00988315341f3856c8fcb31043da82730fc93116022830b0045310e23288869667126424e84a1166521be234886e988309e413b878285cf0b9c1ce4bc9950e0f8a222c2f1179211ec2224c3f8a9612fc23484510c5a15aa61ec0f7051d30ee00d839c98730a3411f4a4d834a293261bc0f701c1182e23182710ad515560f985a0890b1554527860b152212145454c3588d63082619c34904c60ffc200839b0696008a1a4c39906920ff2618c33f010e2ec2610c54f184108e601980550062014c1468238985f00b411d4c2d82a2050a615c20f165130a62d0854905a23092613c4af034e0722612c46b1847189412e4a1b9412286c44a819d08f9168626084a704ba11ac2d04b0188ce2c0260fc4d1034607fc25781eb050a07225e2c1a3095e128a568c1f315a114f629e846b18392ea625d8bc517520732546ca8d09c9307613a854f0ad52d8e10a8b2896c315ec5b1422d81fa08b25aec54916b915662ac8b60962715ec58942e5808a0b92287c2a7183d033e15b80ce82e32a8c0b844838906143a5c0c5591701300e2558c1c95c701045714bdf857a300a5e8c0ed17bd2dae2158b6a927b05f449e4b8b81fa2f4221ec4af08790ece0c283b287e712cc1f942ff832e0bfa1a6c2bb069909660cb825884ab03cc12a4b8582fa2e2a21bc4a7086d2a2625883f2918312344604a05895228123a2c5631709022e049808a8c9f063432744438ae62a220c5c18b0e89038e01b80e286470c8c2214b4b8a8a2d2a606c2a703e6307a51ec2c11479084e1098c0c95b30cf456c81090545308613b856a983f267c5f04b6d83fe2db260ec2bd0b52161a5e3c2bd0b0d033e2a281590c822f1c0d481a50046084c067824098370cfc2004b7185722dc260cc56308c1305e19a83f685ff0cbc17f4c1580c6017426e8c13899e0812608c49106f1303e26e837697470cbc5d1407781462cb203ac07700ea128a606c2110045302e267833b095a128a571c0f515c52d062bd8b4098132ca45378c07821a042454b4c05814601ca0ecc4c303b10a2e258828a98072ddc25c851d0b11))) (q (q (ReplayFast.packedGroup 6 0x238446e839f18f10b7e122828704ee082c16f85af07d6285c1f68819105621a216fc20b05be1fcc37886f30c5a20ca16fcb650cce16e41f5820b048a12dc2c485870a3a16cc16f8b45080e2d241bf842285bf201416f8c6e8c970cec1c383508c5b192c1db4605870e133c5634601835a2b4a2e4c42b160912c615a8858890f15e456a446f8af229a2222c57515c90ede15a8111054614741db8652888715ec3ea42df857a0b7a212c55b19110dce1c38372880312c463d43d7907e11ac41a43b7892216221c7c62d0cdd0a662bb855d0a620f8c53d80f907ad092e2d98af2841709dc1f584010b921334122838f07da082c50b843d16a2276a105c38f076e15cc105854f0a6e10043d48b650cbe25d4153844307da09dc32e86010492057412583eb0b9213342bb8245053216745078bc1148e271a14cc4af05310ede1f68975054e0fac3d482770a6e0914143879b11b60e4422242998b6e15cc545846f072219542138487084a23fc14c83b7020e23ec60d804505ba2d2c38883450f9a196a237c6fd0df630ca221c8470f4a0e442378654871f09dc105854f16ca1974300824b01aa197c2db85c908020e3c2ae841307260f8c1ee832707ee014c209855d07260f8c02287a6871f17242ae82770416153c5b2865d0c02092c06a865f0b6e25d415382a507d61ea420085370f4a11bc222838f082e0f8c1ee832707ee040c06888310c0a021c3b08443024911be213842910b611bc42f47a992ea10042e485a909560a942c345c984ee0a4412285c90b5e0b2c60047a7895e133c1a2839308221834087810702160a6454b819f14e917263d384010956082c2a78b650cba25d415382a50a6e2b142b9828b069a1ea421385c9072218ec3ce47a7880212ac4ba82a7158a0d343d345ff857a2832200c5370a9e082c2b984010b6a0fac5b2865f0bfe292c1f689010caa0e444238851082a05222ffc2770416153c5b2865d0c02092c2008ac510d218ec2ff44018a9e082c5b2865f12ea0a94200497584ee31dc5b24401987a16dc29b85730b6605141a2841507fa10041c7810712ea1952623c2bd187b12e42c34ac5983a1034562485d8ac2217260ec6770c562d92322c5370c892d961f5853716c9300650889cb1782291a5e3c4cf06ed138e26084e28c6b133c31a4bc58a7230722b4c5350ad1144e3158512973b15d45ce4bb989722dc25d3c2b70e75217618683e2837f068c0f641b5836a06fc25144718996117a182c4710ac2132c182845a8683132442e408181020d041ab4b9d89ba2b92221c10708852dd6269855b18a92d9e18382e8968b0cfc564851b07f92ce607c8c1696470e4c2088b230c191d0e0d18742952b104c5ba443788d62a5421b4b238ac20c345a98bd507c52c2e2a48ac2960b10b42398904959312dc2c44abb8996158c50d4ab996e605ca2dec4c9034216f255ac4070b212a4628a826a835f13442bc84ad035d0d2e24c81cc821f043c1a5840494c312bc0e64a49867e2ffa50dc54d07ce0e44317862b07722ce42fe42a185660a824f0c4af18c1273e14281ec8433085c10c499f94ce12e42bc8c608c7f2ffc24b863e85f3278417c832b0a0925762ae853091a700d4018895a8543044415083ff0b3a16162c2851b0a3a216608882a30942100a415c1110c1920a6019803104811ff613b820b133d169e20a85a68f9f161456485888f9b06a4251457183322d42241c57109051ee62648a908c1f07c458245fb8a9215c43dc45138c1e17ea241c4830a26195c30985fb8cee17ea3dcc27904120a9c3dc839f0907121c24147b9854e09e463c479f944a287c1d489608f0f13445e2477f865a0fda3bec1351269188615a81110c411de62bb84db15711d760888b668e9301745dc4741882a198a332c4b70cc91ce625b8bc68dbf0ab45504665856a161a325c111149118fe2098aba8c6f0e1c58545118b6e15cc15382090a221952302c2b705bd17e620a8474835f0cfc3388ad707320e6c0d784a28afb12b41c38bb2888f0c8c1d1c0850102023c1bb4339841e0ab43e042df83fe0b4e0d18ab485130e1c114c33b167d07ee19582f8828b16d416f814507e608a42af84b7069a0af429e85890a3a1e844008c830ebe0b140fd4229896e0d34143877f0f420a244008573054e082415e83eb0a6e234c3e78b650452197c1d18c00851312dc1a682b50b1214740d38ab70f8231320a2c5b507e60512115c0c500ea044a114c6df16c905162da84b7069a14dc16983eb067208ac3cf8279054e0824606875d051215bc32f85f9045205142be428988c611a442c422b8b6a0b4c19c846b0456157c25b834d05120b1415e84b7069a162428e81fb83461d0455a828503f6099c61e826e8513129c2138573088e0a2439c4339867214f43fe4439856a0afa19cc3eb0a6e11ac253833904f215bc332863f0c6210e462381450afa14f43a44339896e0d3429e8786851306840f984c30c9618dc14482eb0672021c1ac457d857a1d0229ec2b50743069c51e42d38b6a12dc1a6853d07d60b4c3e6877d08d608ae153820904f208aa169c4b7069a14dc5b2865f0bf20e843cf82a705a62e9c15e808703e205140e343a18a6e2d94332863f189e0e8421b453d8b6a12dc29b83eb168a12dc1a6851d0afa14f43e087790f721ff42a78605028a1d060d186408a7b) (ReplayFast.packedGroup 6 0x21842a287f3109e146c1f683e5081620f44448b1f159115164308c57082a21822a1c5b3188d145e25c82b3034e2e242c4450b89b20df226bc5930c7a16442c784c90fba154c43e87711566213a241c3910aa6120a261c3450805111e0518204884b2dec0944413885a10ac23c440582720aec3e7402d8476063c01642418272090411e819516a10efe2bc8c408773137c2d943a387d60f9442a438f827200cc018823e846704e402a80330062014c61c4197877e0fb20b4c19708c104e626b81690272134c1dc823307ce150c28a840b143618cc211883106fe08a209cc54310be08cc1d883ed07720f9c1c8854d02d204e42a2854308ce19bc418865d09b2102c31185590fa20e3c51f8a410ca21f54239438f867616d41c38b3e84670e3c14882330826074c223885902d10dce19d8372871f111c1c7854302d208cc3de8417080a1f421c7c1390772104c1d1854f08ce0e3c58043a38466104c0e9844702d215142a18515082e0e8c31b883a8467150c21285b50a860ee422385170f960fac1f68b6504ee19a42dd84c305aa0a9461381a7095e30ac0e68233022e26d2261c543088e1f2c1dc8b650cd216ec13b8c8c884b150c1dc8447173e1f2c20981390a6609dc26188510a16118c233884d0a2a05a42128ac1099a12bc1b185008a17150c1dc84470f9609dc209853302722e7c2618851184219a42dd88250c1e09dc16c44c3894e11ac2614413888e05a41dc85430a2a104c2cd8a4b02d1104e22383b90a86104c3a3820b0e961d8438981688827111c1dc85430b6a169c28b84130ada1f42209c1690772150c28d820b08261fc428588028827104c40145178a2e1f2a2d3c33902d1166e3ad87cb154e145e10587f8888f111c28b81690a8614542d388468a2f2fcc0b4444782d2150c28a844714961d04423444782d20b142a285430a36146428b85150b3616742da8637104a1bb437788310c1a111c1a28263095e2e4231bc6630c6e16d22b6c5190a2e27822b4c5b51495135e2f18168898707cc2618a8c888f0d142234437895e2db20b4c1690a8621a409c854309ae05a444683b90a6615a41f5863b10ae153441984368ad3150c0b4884489af150c0b48845070e2d240b4854310d111be134845d96d60b3222dc54d166d113e40c820b0fcd0e8e28d8515082e1d72149cb7316a62ce442e41db88ce113a0b4c40d02d106be3ef8ac5102505ae11b826a82d30ee40b48c1d0c7905a63a286770c560ee42a4858b0272150c1f5866f0ad2119c0b4816b035e1dbc2688292835f132c26b877282d70ee409c862b0a9219bc23384630a660fac2b685690a86146c28a81db18d6286c22e845b07461f0c36287cb0fa21f1c3a3830b035e05ac13143a3976e05b4349875b0eaa1d8418587a683b709c42c585430a3a146428a876f05261f6c42f883b08de076c329416982720ee43a286770c561524337846707d615a42c5816909aa133c149416983a60ee409c87450cee18ac2a4866f08ce0fac2b4858b0a8a150c0b482930fb2217c41d833f095a18dc1c3857d0cb20e8a3ecc63b10bd05a628a854307721d1433b85490c5619bc23181d30a3631ac50d845d08b605a45b987ca82d305b40b48b7317ba1bec42388250f4f098c338474596fa0ee236fc85d061a1f843a280dd1559111e18382e9190e2a521dcc5430f4e1b7c43283b90a8a0e1c267833f095a15f422383508f4f203c36fc543108116ae2f5860887e3146c28a8bc907b10ee61dc840d0fe90ee62a188410a861cb439788770fea162c2d5887309821f6442983ed0aa61e9c1f283910cf219dc318862f101a0fc41dc888301ae0bec3f18a450dbe0b3451847d98fea162c2a185ab027215143ec880b082211cc52148db87ca214a43bc54310c921ce2a188888fb313541a285450a3614542088b23061a1f845a98ab30e8a0cc43ec480f8a32145c1bd480d8272129c2a185190a2e2b441bd87749017118c2328b7311051ffe26085928feb150c43285430b6a1fd428a87408feb150c44747ed89a211ba3ecc46108b61f640b4847c832f0ca40cb847c8ebb13545bf47138eba1674202c51d0a360ab408882a30942101209cc5430a8a04e443d885b0bc7146c3f941398a8a150c43b853307d615243f687690f7219dc315856d04e22d943eb867b0bc6162c28d85150272035438982cd14f91c4e38987110dbe216a09cc40d0272041c42d867110691fb62a2854310ee15241f58533081a2d743eb85910cee19ec31585b90cde118c5db886d08d221cc2688877081a162c1f585af08460dfc56388348f77028404746258a921894585478988d2119443b46679016199c407854907d61fb446e880d16321e2459d8a528ccf1fb43ff833f101a12dc46d87f5101615341f2839111ba2c643c48a530cba199c31185b917020ee421187bb05f60dfc2af808106ae169c04284d906ee0b1404748db901a292c2d4880b11b6051246ec40d101e102c3ff87f511b70d145ff4859858e2fca419c2eb18611fce1a2841507f91f562568659067615f41c383a28f9b0ccc5f847a984f214e42b547a78812154c56146f1949e1ee2181c30303e914262828509095616ba0bec17d1235196e0518c13180919564e689db07522552329c4ad073f16bc28142df873e0af416f439f8b5e0b7c1528245050e1edc10382770a9e)) (q (ReplayFast.packedGroup 6 0x443b982c6805700ac1d988f70ace0c84479402b8056231409e818108ca09fc2d58146805700140e981810076064c0de88c31122087c13f860911f2009c056820509f613fc47888fd01361712002c00501d2190c45b40058592052c2298181007600ac0de8891004e17042df85cd0bda0584002807a805700ec462802b027a17ca0a5c14b048a091c26b88a888a710ac216831111f2114c30388a911ee23f418bc31711de0d8c1b288f5026e224a0bec8f1062a23ba0a5c2710376052c12388a9113e231411280ed122e00ec16488f902fa181e215842d06220c6c22988f686370c4418d831708db1e9c47741bb8a5a14640dd823d1185052e44f80ed122e06040ae803b118a04f411281610bde17b42f38607029609fc16483b30b7e11b447b4465843e230c46282250c450ece215842d127623e2164c18108ca231409e83b3116e17b41648161115209cc2f280b9017e227c4568bd10bba17ac5c245e5848a091c54288a8876722dc2f28465118a04f45c283b30c47088444f812111c9119623288cf01320b4445b88910b4b048c472446584e214b428c81bb118608f445b80fb0c85114e0cd84fb08ed0b260c0824702c108be2338465049507ae01f804303dd01e6117807914ce1f9a03cc2c9045e07ac0ba80790376114c296851911be23343f28247047e135c4554175885a10c40c681748643040c32142c98b4a16ba0f5c22f0592188c0f583210595197616f87b48c4716943b841eb892a12740f5838f11d50b261648321856201e2164c321045e01e422982c911ae09cc39e45a580f20aec22985a511ae01e41178b348b4b08bc3f2438f885a10c40c8817480f301e4471845311aa0e3c2d2862315fa1972311c22f08a6188c46a838f0d6a1972311c52d11aa10b428c86ca8b4b08bc165438f8082010c311407988a610ac03c838f0022012c58486b701a622621c7c07914ce1cd43db82a70cba206203cc22f085a1464229852d047621ac1908495093a10ac03c804f007e1a640f68a6703fe20dc39585ad0ded01e6190870f14ce114c296838f0a32169454b822f085a08ec435823d06421274246877700fe01e40e681e509ae235c4648247114d1c3e117842d0a32114c296823b10d608f41c78495093a123405d8a9700de1c3c1488589059607bc3bb470f88a614b41c78519047a02ec54b822f085a08ec435806f045e125424e8c070e9a0b2c0f746cb847608f443584d70c450c86117842d0862074c0bc8321059223240af8a67110d0c862968b29085a10c411781d302f20c840e9822f085a1b2c0af8721180d188e4528247118d115e31188b888a7115c117873f08a5188e457844d11750c8616788c886370c6c19088f2829723140a588ca8a0710b42188bca88af1c3c311822f092a123439287130a06312407e84568e4b0414117828d00c60fda389ca670b5d1b2e365872302be1a62387ca670c461c3c2d689048e1f299c387842b085a1c4a387c42b085a220443a84670495197624e852d0eb9188e216822f033a10ac5c984788b930674311422f94ce08ba1cfc2790a1d08be2d7822f0eaa2412117c22f073e1724215842d0e1e19740de893b0a5a146452e88bc8cbb06743118495091a1972378c2a7103119762d78506845f0e7c32e86f10e4a08bc2e484370eaa10b43d582ff0e4d1eae16688ea8e4f1974215839f0de21c942e4822f091a12740e682830e6e1eac118842d12760cd422b47258cba1bc424e848d056e073a22bc45711451bc61cf85c90a3e1274296848d086a072c3928acf03fe03dc166826e8cbb0ac432e839f02021274246864303991976296849d05460e7c3aa848d1176073c215842d0066301c0278234873f0e7c2d788bc873f172421684310cba0e7c0c681ff02e50e7e1cf889b0b92147c24a849b093a14b424682670de21c9c166893318111c9e2e481ff0cb91bc6091811916c61c9a32ec48d073e12740e4839f093a123409181ca873f172432e88c308b20e7a32ec0331136172428f8495093614b4246865d032607fc55186f104cd19762968519056e08f424e848d0cb91eae019819315bd1e9e216842f07920c3a3b9c495093614b42468c088ee31724231839f891a12541cf476f8656114a3aecc0705451d56215842d10f6221c233888e8e8b147c296842d086209a43278baa8e4f127424681cb03fe0b32392c49d091a072c0ff820115451c4e621887a8caf10c421787128b93195c2e48a670b591bd62468519024616222e4c5c9085a1bd2389c26315ad1bde21689050deb1bd4235846511091bd6215842d10de21e2378cc09059919a628f852d03ca0784133465d839a047c45a88b305a222c232cc2ad0475195e2158875085a2204125846714ce16b42e44653817e2e6a228c54b0a6a119c59884508c6f13541868c188c470ccc209460f86622b722d3c48b1821166e378865c8ae708643d5450b868a142a2b6c4d906760df22acc4cf008a00fc19d8acc8a8b134c2ad8c6a8a77133c248835f0a0113ce279840b0c761fda279c4070816044430686f50dee0ac454f44d781722d7a213c04509e5092e125881110c21c9c392862d1111092e125863b10c1092e444884f0722151444585530ae6092c43884270a7615643d782090cae19dc26b45598a8a101226bc5451116213c20484d68a8b218420a88610c76) (ReplayFast.packedGroup 6 0x32c57b85b28197032c029805707ee014c0288031006a04ec32a40cb81962bdc26d85b50dd20cec22240cb95ee025c029805701961b4c10586bd058a0fdc1f5813d016e1ca209ec20b0d7a015402b847d0e162edc38b8467145d032e04b805500ae032c23e8433016e05d42fc87028197025c09e864d00a6015c1fb83eb006200d4065846b12ca0eac51b40cb8aee00cc01a8175176e032c25284490dc61c44533837a819700bc01980cb016e1c2423484bf034612e463684e48197015402b871101961bb209ec05300ae0fdc3158147027a0584235817582c6082c0b2c6d1016e1b5a0b1c6b9016e1b120b0c3eb0b6a014c028805500ae02dc23e813b13b1051e2a584690cdd04f61f58537027a118c2358bb70e1202dc38e413d858a11d402a8057112e15bc138813d08f628ba09ec05500ae2edc522816f08fa099405b83d50df5025e158813d0b462bdc04b85b4827b04f421c8734827b1b2439880d905bd03be364873104161b6a074c53503b5036639886c90466082c10786da819700cc01a84b308f61122064c565027208341df40b78a821002059c2bb0135028e15e8096813704e41068828812f068c25c893280ef0d14383406d808600fc250849703dd01ae0f0818d088d019e07d813a80bb028c0b0400180021dbc02e4063833a29e202ec49b085610bc59f82f6807303d45bd4005808201141ef40018002227c0028ad7022a22da002c001113e126c2468519116e047c0908359000900ae198889c800f02e45ed40058b1220c2000c00100ba23640658187030a233c0dd88c48003019c478805d11b203b400088a9016a001c448802b019a177400285eb013a04f446788cb0e8a05d2015c05d11b2089411188c503862392003c001115202d401c806711e2017446c80ed01360014066821f044a231422c88fd0cc1001605a803911e2017446c80ed005210b421785d70bba177c2e2831111fa0c54477830f076203641228247071e232a000c06711e2017446c80ed0052032403185dd000a000444980370b82179c00388c5044a24fa003c06711e2001401480c900ba23640768001112600dc2e085cd00c617740208431085e00cc003821f019a02cc05b8023115a01b45758890800f017406581bb119e00dc46c80ed005210ac14284591196058c47b400180ce23c400280630bba0324020805d11b203b4014842b00d6233c00088c50066194c45680b7019a087c111828508b2239446588f7038600ac44885cd028d000603185dd00ce23c400280c900ba23640768029044a0334000800715c101ae020805d11b203b406581bb118a08945e880cd115a02cc329805300ee19a406f400580ba23640768091013a025c04d88cf1126224445b800500d6232c0f0808e80c7019c47885eb00c6027404b813d119e224c465818d03c22a8a031c06711e2032402e88d901da00a424a848d0b8a00f401d803711de232c44980e900c60c9c1948aa311e623dc0f08567119e1414270824a81d300a403388f10192017446c80ed0b8a00dc449803d11de1e9c1b788f3083e23d2064c311063a0c5423688f280cf0174065852d0a32019c15b823c80cf22dc02e88d901da02bc0338005119605d43a2807b81ea04ea033c07b115a02dc02e88d901da019c06685dd0ba2233c064814711210326467805d11b2048c16888e480cf01ec456805d11b2019c07680cb0052147c295852d0a4a10ac28c82250446231447280330376116458482850386233c47b88cb1122026401d892f0b9e170c5dd831b11de0d9458a407b80ba032c296851902fa01ec11f8165118101ee45b817d00ba032c24e848d037604640e64067885610b40bd8189030e23dc46784fd066611da02ec8b701d2233c07780c900ba173424d852b091a146408c811711220d642c4809900f6019c449836707fa20c20bec117116d059608c88b682c3079459640ef80ba173445680ef1122051c07488ce828f026449740ef915a22dc07785a5016e01742ec80cd043e089c21a88c481df040406480ab005e01742f380ef01d623cc454833114da2b8c4658195028e2312064c8b700ba179c06488cb027a173424d848d00fa224408b86f506a22b5c418414b80ce01ea0a3c123127a239209ec8f1013a026c4678891116e048c0de88e5127a231202ec05d0193140c12888e880bb232c09e88a901d6051c014803b0296170402e80c9112202644678571116d032601788cb027a22a40758147005200ec0a585c1019614ac29680e9119e025445b8893007e01ac08b80c8829722a4188814b0b920c5c47b414b885610b40b0413d827a052c467413d892a12740f8813d03da023445b80f7027504f609e8091013202544488b95112504f6465817f11d20174465803b005210ac21681650b820c4409e4165893a03bc4798bd5058e2c941434161846a23f20a5c0f71892017602e825311d1051e0bf8183119e0ecc47b413d863608d447b405d848a232c01d85ef0bc200a428f852d0a4a10b428c88a901d602d406c83b101d2233c0bf814b027a0174048814705ca170444988ef03aa0bf40b2414b81d602d406c83b10a3e14b4292842d0a32018408282e511e60ed447741478a3e14b4292842d0a32017404880a505ca05f42e0413d827622da074cba5116d00ae01d81830b81001600281d3005609142f288e90016)))) (q (q (q (ReplayFast.packedGroup 6 0x89e2bb895c8437000c294821d0436069c31a40578202015a0b1c49f02c503ae2bd8600814714d405140b581d602d20f7c31305b50096107802483cb0e545b341db882a142a0ebc1391915073609c8b4c839704e45a041c38272212a0cdc1390475063609c823c82e704e412c4165895230b20b1c493166505761d88b8682b714d461441478a92308a0a0c53518690336001833503362b9a05ac0b5019904f61708bf8824f04e421f40ef84de099c0618c3680ef011401f81f501de10645a4803f008a036403b81f501de10641a28377093212f409e8127080e154421486dd0dde0edc1a683910d9a1634351412781de011401f81f508320d141bb84d50e3e011401f81f501de10641a2837709aa036400a804f0dca0d44093854105e904f609e8533168e1bba09ec045007e07d40778b490831049e022803f03ea03bc20c834501b20d5c6078ac9007e0104310811d02460b3406540ef845218ec37040df856a0a2a03bc6f300ee125c59f4077807e011403b837681b3122c2488376816f145428d83de8167012c024813a813710844e9409784b614c203cc37106da128a037c139047d015e5cc813a80ab04e4129828680a70284523405180061f3201ac027012616fa019c35d09ed00c61328b6f04d100be31586030a9e09d45e2824908c62dd2012c1390cb1003608c80f5017e037c01c8bc300de0afc31d8112801712e40e381cd0282056a004c2690c9e09aa001c1e5028e002400187348013002c0048003012e07cc349400b8016000c3944009812e0024028808f00160154102800d00a600c4019813b129a269c48f8a5f133204dc112896b04862692005c00b001b000c358400b80061cb413c80970d26070c36b82a71901000e00180550016026c029828f001a00c40198aff044e075a001c575012e014402a8233040a12ac005807914ce1334006807300a6015c1fb809b051e02dc018802f004a00d435486ad0cfe0fac0778a3912ce24544a2827b04fa0bb40498002801b002c03c809700a200bc01980550b5208140e3400b8576049c09e80b301b2003402a809702e601e42af8053051e002c31f80e104d6147425c8580824f04f4059857f024e18ec03c805500a60a3c006809702e601442d482050abe00bc005803301c20994135859d0a5e31a41fe412780a20ad4029800b001204ec093413d856a01e404b805300a2002c00484d3027a16a4047813b024e01e40288057031a10541a2838d06f104f603c80b30abe1d0406cc05300a204ec02a8053051e1c043528279137102ce02a8053051e015c1fb813d11a501e60a380b3012e1a5c03c8051005e00cc02a84b9057a316c62e81f1040a13bc537809b0db61cc41cf86b48167051c02980550e6202cc35a828f04f2075c2ff40b3828e02cc06c4147848e07bc0b1815d028e072a0aec09700a201540ae8205048e00cc54c416383de025c028805502ba081412381db006615540b18a9902c9058e0ed81ef0aaa091c05b8ac518fe058c05986a883df01540ae8057048e02dc23e81db04961c3413f871b03de1ee42a98b730df107be123809700a201540ae8205006607bc54c86d483df05740ed82470cea16dc5f081ef0d5909fe25384c915a219242c741cb8a9205740ed8031005e1b4c355820903961ee415286750b6e19ac083812c848f057439481db03e609fc15c872d00a6015462d82470dae0aac358828f04f227d215cc15d012e014402a820484ff05742c585ac847304e44044227806200cc110822312ad075e018803313ca089c4af41cb841216f20aec1db0992072c13f84ab01360ae462d893303e2067c0d386d502ca1a7411c854908c6119c13c87b90cce19e433b85f50c56075c0ae8af10bee1b3a15cc1db039609fc2558c5b005e00cc62e809b006a0ae416484ff06aa1a82164c1cb18b607c40ed84c904fe026c15c86ad0a921ee433c85f509120574562869b00a62b3c14884ab0b16025c2c185150a3a2ba215cc1f103b6072c04d84c90412143c1538be1027a09e42de86110aa615442fa86f90e3612240ae863684ff1cb462d84af03e224cc04d81a70d620e7c36b41cb857a1cb425782a503b600bc0198549048e1b5c0d382ab03961ac43dc81f104f22b6a123c549054a076c2de8209056e1ac211cc1db0daa059434e85490a6a09e42cd856a83b7076c04d80970d260aec0ed41ef812e014402a82b903dd076e04b86930d0208e434584ab03b60a9404b8933034e0a9c34241db83b6025c340805300aa015c347828f07ee09e41f58a0a83b7025c34982b5012e076c3474239812e014402a84df040a1a4c119c2bd18b507be1028c5a83cb0adc04d41db812e1a142fd8680838712bc57641bb89821392051c5491849025e0518096828f0ae404d4097812e00bc01980350e5a1bb40d18af70976072c39481f1028e1ac45a585a10e21051e04b858b15ee16b4396805300aa087c0a3418d896e00bc01a833f06b1060e254844a82fb0cec1ac417b826a04c44b94175924e04cc48c409b813608e20b0c99b044e26c209ec13d0d5a09cc360413d84ee09e434d41278226049a065c985170625ba04bc097056e04f402a805301961cc435a8147851e09e4077c053006200d402b895f142a0ea41fb8a16812f04f404b80cb01de1b6c04d86b5054e1ad4398805300aa0a3c13c8a0c827b) (ReplayFast.packedGroup 6 0x11561b18455178d0c3e187816283d31594135407983d201e21f7c56507dd110e221890c88ff133c2d3850688b311145c640318aca00c21c7c459071d0f7628a851b07b90ae60fa82b907a1000e216800288ef0bbc1ad434b94ce0d2a236c46908d61d8a1a5c1a709720d2c1cb84a285670acc236447584e62c9a11dc26f04d2225411d446d973a0a7411f41d988d209dc61f850d0aad01be106806e834306840ec420784161efa017c207005d11961c8853f0a2100de24282730c3500d601b803488a714ec5e344478302061c4f44443812624aa21fc3eb11b50ed606383b488630f941f58822873f07341b8839e8463264c4be8131126d071e0ca81c704620a3a212c0af148d1076255858687f7108451543a3841a06321bbc1dd05990c0618085b086c7124c24c8504837b06f40b0435787ca1e6a195c43f13750a2e145834f00150c964d4842113550c8e09c8758862f07544a1430986560c94174422d8fe207de4208ac50f8d06ae3cb84670f25062e1ab883080ab015428c848d0b1206ac00082eb063e015428c848d0b12062c41841ab8b6222f20c5c2fd00ab0c240fb842503560c2425585870f9e0abc2ba851b0a2a0c6c20c809b13ae13b427f89ad1392062c02a828717320afc0398175021208b41d3895286130b940d541f7883216cc0fb41ab884a06ac25c83018b66161a0d5c425051615d425587cf0b0e04e40d584190636272404d82cd09fe13b43c381a3062e273c5da41ab884a1f3c09c830103561fec3ce82a7074626fa0d5c4250f9e146c26184ab051615d420583e513ae06ac1fd84cf070e15f418f8c0b010a0c8c1bb816303d2271a180c425051615d4180833f099e0e1c2be831f18160214191837702c607a44e3842113890c06212840d060227244cf82cc860310942ba828b09561f3c28d84c3081a06ac2c383fb099e128c26784c307f610740d282630842271427f8442835726fc4eb89c707f60b3426781dd090e06ac17c89ab04c60b4417489b506c60c2418082350a09109621882e5088e10c42d88579084a0dec227c2cd139510962d8843503ee0d8c0fe8425165e2092212c2550849112e0d587ec883716bc1a8409b8836026a223c43105ca111a20ec2cd03461072224c1a50045111e2188579068a1e1c16685af1395110e17c836305d110fe4d982d1134d10d64ed842113a9026e04d89d6883b15e455f41f783ee277a20dc41b083a2742219c9bf084226f2218c8470b5e07dc2d7886507d2106451f433589da0cd2217c4af155d10ae24884970a0d10a63e9820b10090d5e00082eb010e0d62104c5490412144c529433589ea128a05fc01d06e202fc1ab4331866a0cc42824427889e223a20fc03f008a07d21cac39506a1080e100820300c9074613981d08803275420e89de83bb07740f384a2826b04d449143f9927225fc098899487df0864134421b8a5a086a077c52f01dd03a62a580e882f31f240bc4327963a0c9a1b9c09900f90d0e2678372853703d432141e58686079212cc29b04b109ee250827a8573126c24a837882fb04740be418b857226da0bcc18b02f208440cd43d9931625dc09989de877f029c4fe413792ee277c09b892a876f0c5c03943b587f230ea194c329135d0ece4ac83ab13f507660f981d88753137c2da4359891a126c1ac439f842606320e0c33b176106de0db81c109450e5e2488b568697122c1a5439597d62fa4089438f838a1d5a110c1f300e105860b0894b129e08844a843758f123144436401d803200721b8c01b18a50db619d8376803b007408941b9838a06e40a6823f09450d5e03a8022844b04340114035806a1754045416182c2088c112899c86ab028403d4351931624ac0988976868f247c4b5813713590d0634a86c706821cda19ec4e908fe139a0bec17d07190ca64e182d113710c9e3288a9c863f12b4325431982060fba034c31900d10bce2ce85ae85730b444e04097950604e404b417f93da05fc4fa423d83120c7a0bdc2150571025e1e0809682eb08f40bd8174847b24744b481371311078e498898d026225e2047c139085a158c3ac4051820202bc0284017802e023a0dac13f03c6010c1978441036a08f4179432187022e82157c139055d01c6153807084cb0104021826486371034205884883d7124c24581ea862f07a41b084a2862715243d44311881a1ffa186cbbf052d0a5610482a705290b8629f8209090507f60308b4e83330364283408d811a07f40df4195833206540e342d7895613342d4850083f3024c49741d194a218f20c8c2a306ea14b410e82c882db08340cd407185ae2bbc24040038ac613546358637061a2dcc0b681910006149c12d83470fc20df419980a500e201cc0fc84b303a1000e5b98637032205b4186856309aa31ac17083d910ba037407c823f00060df20acc2ab1856069c1078b69096a056450940038006183a17ec0030cad0bde001842685db000c2b942e580062a82170c0030dbd0b6e001862c8593000c31a42198006086215cc00318e109fe0018c4484fb000c571427b80062b62067c003019d084e001821284c7000c131427580062d8212dc003072d0966001844284a7000c589424980062a6a123c00315cd090e0018646847f000c556423d80060cf211dc00314d908ce0018a628047000c011406580060192114c4cd18b1)) (q (ReplayFast.packedGroup 6 0xfd437e83e9138d08a611485a900ed08a62d98045007e076c0a24225844a107c2d98045007e16641b686ea844b156437542238096010c020804d069e32441478a90843b2aac20c4213808a010c2658c1882eb00fc02080cb06a20bcc0ba407b89be012402681d303e601ea104c34507f9081e13b8273028107e609c82130851070604381c083c700fc022841f0ada12220e8c1e3054e0744103821d03f2082420684c10b260dfc33d85b9084618ec1ab421d882a07440f182070b6a05220e8c1d103c508260f18b49054e1e62103c2a70f61074615381d083f31bc43db41e38f1615e43f88c3116920a2431d837b05d60dfc40987f90e9614fc205839107ca07cc21186330c7218a42dd83af04460b620eec2cd0af20cfc25d837705a5076625781ff037e04fc0e441d185121e620a0c7b302821ce43cb419d881a277a0a0c7a30f6605041448796828316cc078c5e3168d00162b2800505d9029e053813a81c715d425582c8812f05041e58a9c80072acc001409387a20f82048c2d1004d01ee1028027812226bc03d802703c6019e050806680f7256403d89ae812326bc08a895900f70e9c5aa8a02807703fc12a84d701722a0c53f83c10645009e01d895901ea0d54071893113f201ec5fa85c7014e2e5c4ff890f13ea03b4048898d0ce6097c0bf802717ce280a048c35500f624c4053890f0122173c0fc4091807625644fc8bf5172e27d4076807b01ea171c4ff809106aa038c01485db047a2f4462f8a0713c6087c1d9844117b100ee0ce89f511a202e407a89f91742135c53f811f012e097c4878a0313d205fc078803b03b1009e049802703a1076601380f500f6171c04880a113fe24c40e8caf515d5067605c8bfb13f1054e04f8361092102c60ce82328153126415880a9156e0a740d3864102a6008404380b106b6305417a40b1956e079c15881a70c82064c05884f1040902a60548125843a042459440a9810e0ac40d38ba904f62a3c3208ab7032612ec2bd812514b22ca40ee8215045202a2092c0870562069c5d4827b151e190455b8193097615ec1bd8124835719743c1412582120434054802309e211da054c27b0be2081406980ad01520494177822481cb06ac0728840835710340d581d10cea1f142db882f01921e5c5f08753133e21020e8c1d90f2e0a9c0e841d9869e21020d5c5930b1e18f426488390f8a2acc3a941918c5e06420a0c381150d039e1de83ec806f0a9c01b40e5805e102407384df01ca0ad42c585b307ca0fb451f85850831039e072802f01ce0ad425585530b120abc28d851d096210242c886770c561e3c52a882e81cf1b9c16d882c81cb03941a7802f01ce06ac3ca87970aa62a4c33b862b0bfa11ac0a041ab81ce00bc204879716fa19dc562877b167a2aec0d5814195121e42073c2e1005d0396017840f0aa6162c3f78b7d0cee18ac07284050f0903963f783e714a5030607380c101c900be23688250f1a208c0a08827005e1d3c15e81d90fd20e84162820683b30ad416183a082831b740a087e905b6206a0a0c82308620822017c823005e16a425581410fd2320c5b8878c82830a8440d402f904207cc41182bb09460e8416087bf04ee07640a082d9103e1e34017861e89470aec15a88248577208c41087e9104a31fc3c682bb1042208c3f48c7f0f1a04e46488824828305043f484a30ff9050613b81f305b2187c315814102b22072251c2a708da1e321d0c3a108db0d3c41243a190461e3413c846d137626cc153828707421fa2236c78d08da0a9c4128bdf0fd111b6411878d04f2015c50444498422128a117c449045e1dac235876c88931d9c2368764835306a422444b3899e0de2254c7d110ca082c40144a5827230ba072c4d701ca0632229c4af08a5062e0c58c6e894705440cd449f855a0732170c2a705c10f9e3f783e70fd1111e3b081f310c50006000844680f3000403c44818002120224ec00118e51166000845886ef00041bb444b8002112a0dbc001036d0cd60008334885f0004217432380020c8a05fc001017d077600081dc876f00041db41b9800206e204bc001012d0c860008320836b00040da4033800200ca075c00101d5093e000824e844f000411340c980020322176c00105d9126e000865a84570004115429980020a62164c001059112660008aa880eb000403a449580021de21bdc00106f5121e0008486892300043c3448d8002302a0e5c0010395031600080c4849b0004126448b800213da1e8c00107a10e06000838088eb000458b41c38002070a12cc00104b101ce000807288af000453243c580020f12229c00114dd10b600084a28853000429843ef8852219a1d2c9211252159c49289d686b315242b54135939204d44c2426584ca0fba17ec2a708e9086e22981f484130a9c104419188162d620c5c4af043503be29080ee80d300a403441218af60642000c18b009e012c1fb82fd091a1464000858902420e92000c18b05fa000417586ef0e0a0d6408b8ad6882703d42e342fd885a062c02180450826115c533871e83170bf4533818a874b00041d283ab114112260278049071912161f6805488ab12ac5584413809e01342094363978e11545fb83628907157c53e442b88562f1a223c57914d505fe223817e89030d7c19a4421944a108451143fb87f628c2116c22d1089) (ReplayFast.packedGroup 6 0x12e42ba850503fe06dc00282cd006209941858bfc800b049401f400180f203c415e84b9024216a427c84fb00020fb45ad8c1701f215940eb810500160014145400b834a085c63181c8800b01fc04383ed0aca2f9c5ad8575009a001400f800b0a3a005416e827f05c61abc1c78182802b038c0d1816280170af425c8575085209ac2a08173046e0be45da82e8800b01342b2857501660594132802304d6150409282370d5e29141664001869e03c409084fb0b5201e400a8001000a018c15e8a8903722fd408b800a800b0af4002806303722fd41458bf5057a020c09d8a891922018428a851d08de11e2031c565057a3244544851d02d602da000c4fb09f216a415e8057112a2e6403180010251001621c8a568003015c44a8b9900c6000415e84b9000a07246488a890136049c10e8234800b12e42ba807500ae22545cc8063000212840d381a306e2044c16680730166031c0328541045600141b14065857a08d42b1826f037208dc1ef4001857a12e45a385150a361504094809b037208d4085800107be0c2c0d4401597da03c409084fb09f216a403c82bd0972005406f8b471692145428d851d0a82267c17c82cd04ce0a1411b8bb503920ba420181a500c90056078812109f613e42d482bd002a0d5407a813b01060e5c1bc841907aa2f1a00ac57509720484541818b017e00520c5c0f109f613e42d48079057a15d421c8a570152309c1a58117174610cc19282d112b5048607882bd083901e60d5858b01e20af425c8575031613440d18445086e080c0928199024200fc08b81d9192206e403c836b07e1080e15e81ff09a211145da81a309720b2c55e8a73027e07ae5e78b46831703c414481ab0b1603c40c581ab057a0d3c648853303d603943f741eb881a0fac0f58b5d04f21dea0d5c0f1057a080c60180df069e0b2c14387e5035626cc5048b55054e283c1f58816840703c460183ef069e02a442187d3069e0b7a0fcc28102aa05b20f5c54916fa2e3c32241e38aca0c8a0eec3eb13b503c62a182bd01e2092c564851b163202a42ba87f30f422004641837b0ebd03c62a180f11059029605283b683b71344257845303fe293401f400f801e07e2054c00f0151038e00780e28353003c0d4418b801e062a028c00f00a106e600784848333003c159417d801e0e7a02ac00f00a902fe00780be82f7003c1014175801e06e2090c00f0241033600780cc80c7003c0314165801e0bb20b0c00f05c9037e00782da819f003c16440b3801e086203dc00f02f501de007816480db003c0674065801e098a027c00f04e90136007825a8097003c12c4049801e094a022c00f0491010e00782468083003c121403f801e08fa011c00f0045004e00780648023133424c400f809601b42e3800f0026010c025801101a6005615e8128801f004c007858b007e0104059841a8027004c00a8045008701ec03640158026005434f81110d4d0056009804300921b34007858b0ab20052024c04301be2c24025806d0b8e0ad4008804d051e034c0b04045808a1b62021c043008b044438240438db2004e083800f00da01240228043007e013c03b80130d660a5c309867d0b1e1c7c0ba838d06761354230837d0a8e2ad20bac58b02ea084c1a04175834607fc2688b0e802701dc007858b00da012c009804d168e311c15e84b9151214745e78301051e088c27f84ed00162ed422c8117065500562d984b700da012400a804f15e629c417a817c80f72ee458c834d09ea122203bc291069e0adc007858b00da005402780b30dde1c1425d8c3103ba0bd44e5825709f20c02007c00f00ee01b403d87230b66011402184f908e101ee007873300ee01b40258043007e16bc2d984ff09da13e449683eb037e1a64263807b0e2a119c2288317140101ee00a804f16420fcc178400f80f601dc0ba804b00920114008800f007e01040f181db0b3a044c09d80ca82eb012c024813b0b520114008800f007e076c089817480f701dc036804b009a086c03d82ad033213fc146849f034e30ac08d8a60833301ec0228011002a00fc0f181db0b2a105c1ce81ca80f7066403684f9043615dc0258049034e12044a4813b00f50666024806d009e0e3406cc4d9093101ee026804b051a00fc02083a5040d01de03d806d0092011401f804f03b603641c687050096012401f8041009a013c332807681b301b41c38c470ddd01de09d839480db01b403b407b988e1cda036c0d9044a012c024813b00da0044007803f0082107c20a811306a101b603d806d03d606642a2841f082a1bfa0ccc07b0332010c4f8407b83321514161807b0e321a340af804b0092010c09d89a280f70b0c03d819904361514344804b009a013c23d8691051a28620ccc21b0d7e0664161807b0d05066610d86bf0a8a0134027847b0331086e2af82c1045106662a286c303321aea0f5c41f082a1a1a036c06d03d612520ccc4691469036606c803f008a101c0fa40d981b2089401f8045099e066410d841f0ab20134027823315e61bcc2a284788467012c0228041009e1cdc20b864307ea2cbc37e40d9844a00fc022821b08c6036459e872e81b300fc022821b099e0364021804d009e2bcc23c84610a2a1602114c215160d081e026804b051a00fc02086c3040e31d2112c41f044a08a42d7804b0092013c2ce813b082e))) (q (q (ReplayFast.packedGroup 6 0x1fe000876880f7000441a40798002201a034c563041a0e8c12a845d14f9019e000878a80c300043c580010282082c3c0405f856e0b4a007c139001e0c1c14c405980020ea202bc7ef01ca210a025c139154a012c6154055833e121a027c20d011e29140b7809301dd004e19980af00250126231846b04ae0042023c211151605440cd818f094901163d2876110ca31fc401403d84f21e92019c2ad022a083c120402d8782078a015c4df0e91007e2d98006802300043eb400b8022002c10781390af6007c1e28400803f0fb4008c4350017007c008800b00560152010c0950295007e05785c7148e015a008cc650272115400888308017083c09c800b099a089c2ae8049009e28f4107813908a601140a8802d1515002e005838b0041002e00f8a810af6002c24882ce801700cc107801f05462a040058497007a073405d81db059d00f621e828c806712bc107801f0546002c2bd84ff066a309c5268a6102aa0114055811b0026078c39f818c8043083c00f82a3001615ec0f180050042053c01940058af6078c10782a3150200140a18033821a013200fc13900f606b416781b303620a7c0848023001604e403d8673041e01342508493005615ec1848139007a115c174838b002600cc00f8bd3033500f618383da8067004c0ab801f03c9002e0d3805900c2083c09c857b15020a8c019805f008e0b3c01e8565000a0734005811b09162982023c20f00c2016402f804700660b3c540405f841e0a8c540896d01e60732019c20f00be00ac2bd82bf094a019c06884d1031a03dc03481ed091600cc1af83da80d30d9c1b283da80cf0afc10782a3027215ec4358561018a076a02bc0d1039900ae107802b128e0632023c1e9007b0a0414180128077118c0a34039800216d201ac03f01d500a612682ce803f0e1c0fd400f8af2003a00bc0fd038d00365088a310ace28d2003c00d144a001c052400d9386001c4b083ab00f2287a003c9c3022a2644003897b026224d403389c2800f270c04685e9000e0f245108a23062a003401e83b101ea239c543809709ae04e44b080290536009c04e877f143e07bc3138057141a007c0768046801b0efc4888017025a005c4b0800701ba03d40068935143a2fec12f829b141a27bc013817f01da07545d78034802f239c01d400781ea038401c8991000e289c061877d0142005c19382090635001e4e18083141a026c4c880b3078e001c5ed896101da0f0c510803d17ca288c00f8069077e244200fca0d0302061c0c48185003e27bc4fb8a2913ce01fc50f406980d20c6450f40b3811a270a052c3a712c1026e4e18be3011b104c2104083938628745fa8b96803f28340c289e7141a239c0c08187031227bc4fb801f145101fe03f81270326239c05c80bb017a05c40f081df07f101fe06682eb0f3d007e5d6801f036901e6081877e80eb072c19182ca80e70004422400f8726043c007406587620fa44ed8a9d12ed018e000881480b700043fc403180021d2a00ec05f00c211f422f40198cce14e430e4015819604d45eb824e80131374046400189720d34000400584a205b2000c00109be00240548005002a156c2698c4715122f7c16184eb00322a64142816913b9005600282bd001214f4054800109be12e42ba8c4715122f7c28b859d058600641a58b0d013e00543398bd503fa026a00ac4df08e60d1c00a892880331d242f8826d0c860fdc04d401589be07cc1174009857a00140008c471922146c00487f309be05144174009857a324428d80050fe60022002c0050001002615e84b9010e0fcc5d981c1070a0bd41b8812b025a03ec2e3400589be150a000c0f1099e01e407882bd09720004002800901ba036c00a8413083a0d3c54484ff15060064043808300fe0be400e81a503920534010c389002500760f2802280330af4097401581b6037425c85750a0a07fc100864302f600545ed83d5079e0cdc0f18a83057a15d4544812f010e312c0db40158aea12e424d83028013001400080f109720024282829b05ae0af40dc4009800a03c415e83890012300c0dc400997ea09f2002c0f1057a1074000807901e20af425c85750b52001410085090012029400c82cd002a0d2a00cc167037d0056100812502ea309a004c2bd03f2017c02d8b470a2a147411d400581e201e4000800500122d1c2d482bd0a2a147409c8541004200641378269183e00545c581b9025218ec00e8ab8804316a415e843914ae114c08b81b907ba0da405b40198b520af425c8575059a068c0ff81c90a12054c0ec81ea801303c403c85a9057a10dc0044015974a1094284400b842a11d4135813f0089002615e84b9069e324454485150a3a0024134826b059a0a1457d400980ae2e2c0974005800a0fdc496832d159615d425c800507ee0cc40ff8b5b09360fb45f382f7125a00245958139041a0f140fa4009897200141fb833103fe2d6c1f683050aca2d542d482bd00620b3406f8125034e08541358009027e05b40e780d3002900161f6856516aa16a415e84b903ae041407f8005004200640d282170016099413581ff027e0b3432081cf01be00560de878e800b03fc0828b5516b60fb42d482bd0aea04bc03f804d000a2dcc00a8125007e114a00ac565002a0f8c1af8491059a00c200ac35d060e12441668264800b0fb403f856516b6) (ReplayFast.packedGroup 6 0x2df433b862f0c560adc0fc804b027e035c1f685f70776057c0268a3113e609c416880d504c229dc2248bcd004d012e15b80590096001a026c62b0c5e116c2fe815f089a0232025c2a501da049c2a4853704ba056c106867700f618ac12b860b163500fe03c80a3018d00f607e80908067103405e402d88c6095c0844003800603e400dc029082a00d40a440038abe006c0018025800a038a001c55f003603941f58291000600b40e180251496198c1f683b5132d00962af801b01ca000c01681c302720a441f584d90aee016401982a501ae075c11580251326261c162859d093a171c32180a7072e055a019c0590abe006c0728003005a070c09c829107d613642bb80d70456009415b898e805b029401e803e803700d43a0400381ca000c0528c83009a03cc63e80e0800703941f581070abe15dc09c81c3004a000c1628bf3138e0c840258482800715dc08381c3004a04e407283eb0abe000c20b801b005a276c2ce89c6805b041c2bb83210f7608c42ce89450262260a001c577020e070c012820d027203941f5855f09b2198c02c802d00060384190840b130200cc24e80cb0135000e2af866301e6083409c83eb0aee000c06f84c700a60f6c17d80e900ee020a029c41306aa0ae2016c57702ca275c20580e107a2051c04d402587da039c5aa802d032e026c01281468097014c1184047825a03cc03880a4807f0a9c186403581fa0164014c4150052315a019c13102662502014c10b006603642bb80d7005100ce1a481a880530d14216402580b20f6200bc1f30199001604b8c2b0562069c0028039147a035c01980470096002a002c09718ca05640d382b1150230ac0928005004a09c45fd8017010e046c08b823902a207140148035013d00a602c8955026e20bc05e83ad080e040c3124017834e0ac404b8a81024a00945fd821f0522001402c80070552185c2e886150bb630ac0ca801700ba00a401980ad057e031200bc017004e0dcc48480b51215009604b821f05220ac40028059000e0aa430b85d11856043463281a7150205f4012811502360554014814d065100a6221807d1219001604b81a7056204942bd80d7000a112406740058562025c0d38c2b021a31945408139024a15ec01f82cf00520014173814e807f0ac404b81250af60afc0888047007d025e05c80a9013500b609c802d012d05964eb813312e1058e1e284188073137c01c40af89be2ef2007c0af001d002e005800e80d7137c035401f89be007a00ec4df00390586229800e82bf2aec007415d8856003a0abc4b3001d04b626f812c82a7112c007414f885e003a0a6c4df1205052e18f800e828f0d0c00741458c0a003a081c4df0205033e067800e80ef01dc00741438afa003a095c4df14b50446248800e821f12340074105940a003a07bcb03001d0376267800e81b3133400740d7895e003a065c4ad001d031626f820481870e1c00740bf89be11ca048c501001d00e607b8039017e03643a840398072024205fc039001e292c1f681d309b212640f980270be2190c3a4826d086902ee0a180a8800b0aac002404f8272013a022c111008902e615881608133162c18d400f801e02ea032c08b000d003e04c84f3080e01941c980b9018602fc2ae87c30c1a041c17e800f01b902fe06280b9881a026603284110132030c03283930c1a0a4c08380b9019602fc26286750b6e035c064829701b9035e04c80c3019604ac12540cb9056019204cc10500cb02ec03287c301320316061855f0289026605d80c50aa610242c8867b0b720f94211810f06fe2d22032c245018a0f9412587c301ae00e40328a3b02b902460658aa68117272c010811512c602b44fe83a7146100860138147122602444e58b551462291c21280a1145624e401085cb0ba6175430c831d004e026404581f30705051e04889cb0202029a048c091142102be05780ad014211fa026c54d14aa119432f4005834e15ec0f1800502a201320a1c20f154a050c63741238aee0dea08fc11f02460e8a00dc01b1621051601c874081ef105408882b107fd032e07b814507ca032a0a2c0cb0816051451f859f146105162ca8597145903de2ae83ec80170ab400540cb8abe156c2ae81450abe0a1c2ae80f701d609dc2ad80cb0a46052c5fa8147054a1f04077817716ee057c2cb89ec829726e42cb89b2828f148c1588b430b2e001a0a2c0f706720ab40bc80eb019603bc13b815f028a2fd451d8b51024227aa0a2c9a10b2e268a0a1c49903ce2ada09fc0fd000d011615683fe80030004022403d800200f209ac00103a104be00084a8825b0004223412b800206ba094c0010459049e00081f68243000421f41138002109a087c001107d04260008374820b00042b4410380020f5a07fc001174d03f600085ae81f700043de40f980021f4207bc0010f9503ce000876081e3000439d40ef80021d6a076c001108103ae000885281cb000443240e38002200a070c001108d037e000885e81bb00043d840db80021d1a069c0010ee9033600087768197000442640c780022062062c00110a1030e000888c817f000440940bd800221a205dc00110c502e6000887e816f00043c040b380021eda055c0010f35029600087a4813b00043d6409b800220c204ac0010f8d024e0008798811f00043f8408d800220ea041c00110b5)) (q (ReplayFast.packedGroup 5 0x14000802900060914097400786a6006a000c0170012000418886770cea180c2db80070af2001409a801b0976004431d837b001a03c457c806680230c4433e85bb0cea16dc05b80fb18ce0a5402a80da801b2de401b805a80030004003c00501c6005c00480a50bf60392000c63b0012005c04b8001054a001c231800d04ba11a433e85bb002202746338bb701fd004612e867d0b7610ea003c007001b050403182e101d5001e12e86770c560c4c2fe80aa8003002400b809700b2130400381350132164c33b862b001a0004231831301490006004809700b2001c09a8011176e0002008c01700b2001c0048097001a130409a80990b2619dc31580a5054e09e400c400d82820a9c0314009801a004400482b703f2005c2c58059000a00b400a82cd120e0dec00d4009856e075c00b858b000a0b345db8ab3148a05bc034800901610046006801100b20adc0fc8007004223b402780c5015a272a008c2b7001a07e4008801582562d2c05f401180b200b451a400d801a00b400b858b000a0b2c006846304ae0adc26a8b7301820ee400f840d004228cc04583f9139601ac1b7801d0c85003600b83110cf218c400682b7002207c40f98027002a1d0c0694015856e005403f4027802e0c4433c8631002207cc0f882b7094e138c1bf801b16920b4c079401585a6006a008c01703760cf4253837f003601b45a48082801b0adc00b8059000e056c018800d002201b400d400d802e0adc02c8007002a09c4168802704ba19dc31580050b1607e401c8463005a2edc166844f0056010c00640398a6e15243364015802e097433b862b002a14dc1ac4015802e00c415b8059000e056c12e86790bea001409c858b08c60124016825703ae2edc01f82cd00fe06840108a11011623b4044802b00820052018c0050b162b1413b803f0a6e00ec12b4017802e00c402c8577056e001c00d837b00b2005c001824500720b1c4e580af0041005e018801b002e011c02280bb0225005e1dc802700be005a023c3b9117e006c002837b089d01163218035856e075a018c035000600c41228005003601840018273054e048c16a80470c3e29243018273181a2de40774031806a001400d8067000609cc2bb837b0006091401882c70fd62fcc30f819100b500d600280b3018e006c25d8221019a068c24380bc805f00d4082401b805e01cc00d809a805f00bc2c58129009600bc04a804d0c7a101c022809a809b00bc04a86770c562d94076404b805e0254049804b006e023a017c58b009600bc02b404b8172026a017c02f012617ec047402f813600bc632808e805f03b4064802f07d210242c580fd041a) (q (ReplayFast.packedGroup 3 0x4424783d3079a0072003c0d10202127c00b8015041a047c0378b6b05fe001a009cbf5001a008400980510826034424f8019006a005a00cc00914660d9c1fc400d80020d1406e8161068a003431d8a3b003204845184019800215e40888014801b000c20689df08220fb409089da801300244e54003803600340018671000218ec0a1811d022e0062001c001001a032c2bc839b07320e4c06e80c30286043c0a5800301020214197813d004600bc0a9830e8007000c01e4021800600ca00fc00302c5007600180748033000c0dc401780060b2a00ac003059900460018418801b000c05e400982320192002c0fd0007) (ReplayFast.packedGroup 2 0x14000800d0006029407285fb00490006000800d0012001c005813901ca04bc10688bf003e0772004c007033a000a003c001000e051400d4007801a0084009800714660044000800905360f541aa815c801300241fc8bef07f5001e00780f5000d003e000813b0c86003c05080f702ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17729 : (runProg 6 (evenMask 217) (s17729,get4 s17729 0) p17729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h48 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u48 (R u46 (R u42 Z2349 42) 46) 48)
  have u38 := (R u48 (R u46 (R u42 Z2359 42) 46) 48)
  have u62 := (R u48 (R u46 (R u42 Z2360 42) 46) 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17729 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5562 u45 45),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1221 86),Z7680,(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R Z2345 u110 110),Z3572⟩,⟨⟨(R u78 Z263 78),Z5865,(R u78 Z263 78),(R u78 Z263 78)⟩,Z1422,(R u53 Z2725 53),Z4190⟩,⟨⟨(R u68 Z589 68),(R Z6685 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u103 Z1792 103),Z2906,(R (R Z4638 u45 45) u124 124)⟩,⟨⟨(R u4 Z978 4),Z7284,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u48 Z2050 48),(R Z3205 u110 110),(R Z5325 u62 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5676 u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1299,(R Z7753 u64 64),Z1299,Z1299⟩,(R u48 (R u46 Z2465 46) 48),Z3619⟩,⟨⟨(R u68 Z365 68),Z6150,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1497,(R u117 Z2751 117),(R Z4266 u38 38)⟩,⟨⟨(R u78 Z690 78),(R Z6935 u16 16),(R u78 Z690 78),(R u78 Z690 78)⟩,(R u4 Z1838 4),(R u121 Z2937 121),Z4706⟩,⟨⟨(R u53 Z1038 53),(R (R Z7414 u16 16) u31 31),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u46 (R u42 Z2141 42) 46),Z3258,(R Z5393 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5705 u38 38) u62 62) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1339,(R Z7848 u64 64),Z1339,Z1339⟩,Z2602,Z3784⟩,⟨⟨(R u65 Z427 65),Z6358,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1592,(R u53 Z2808 53),(R Z4358 u124 124)⟩,⟨⟨(R u65 Z843 65),Z7028,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1907 117),(R u121 Z2977 121),(R Z5214 u45 45)⟩,⟨⟨(R u86 Z1118 86),(R Z7450 u16 16),(R u86 Z1118 86),(R u86 Z1118 86)⟩,Z2219,Z3352,(R (R Z5446 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5832 u45 45) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1385,Z2665,Z3860⟩,⟨⟨(R Z541 u79 79),(R Z6531 u64 64),(R Z541 u79 79),(R Z541 u79 79)⟩,(R u65 Z1694 65),Z2878,(R (R Z4484 u38 38) u45 45)⟩,⟨⟨Z938,(R Z7136 u64 64),Z938,Z938⟩,(R u103 Z2007 103),(R u121 Z3039 121),(R (R Z5290 u45 45) u62 62)⟩,⟨⟨Z1161,(R (R Z7488 u16 16) u64 64),Z1161,Z1161⟩,Z2240,Z3424,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5577,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1242 57),(R Z7688 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u48 Z2407 48),Z3585⟩,⟨⟨Z281,(R (R Z5869 u62 62) u124 124),Z281,Z281⟩,(R (R Z1443 u96 96) u124 124),(R u53 Z2736 53),Z4236⟩,⟨⟨(R u78 Z631 78),(R Z6747 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u103 Z1803 103),Z2910,Z4674⟩,⟨⟨(R u4 Z990 4),(R Z7304 u16 16),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u103 Z2062 103),(R Z3209 u110 110),Z5335⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5681 u38 38) u45 45),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1310,(R Z7768 u64 64),Z1310,Z1310⟩,(R u57 (R u53 Z2518 53) 57),Z3696⟩,⟨⟨(R u68 Z372 68),Z6202,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R (R Z1525 u14 14) u22 22) u62 62),(R u117 Z2780 117),Z4290⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z6944 u16 16),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u68 Z1854 68),(R u121 Z2941 121),(R Z4714 u62 62)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z7428 u16 16),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R u42 Z2151 42),Z3292,Z5407⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5795 u45 45),(R u68 Z160 68),(R u68 Z160 68)⟩,(R Z1363 u31 31),Z2609,Z3826⟩,⟨⟨Z436,(R Z6414 u31 31),Z436,Z436⟩,(R Z1601 u96 96),(R u53 Z2821 53),Z4366⟩,⟨⟨(R Z887 u22 22),(R Z7036 u64 64),(R Z887 u22 22),(R Z887 u22 22)⟩,(R u117 Z1914 117),(R u57 Z3000 57),(R Z5227 u45 45)⟩,⟨⟨(R u86 Z1124 86),(R (R Z7458 u16 16) u31 31),(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2224,Z3359,Z5477⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5837 u45 45) u62 62),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1390,Z2671,Z3864⟩,⟨⟨Z546,(R Z6570 u31 31),Z546,Z546⟩,Z1706,(R Z2885 u64 64),(R (R Z4502 u38 38) u124 124)⟩,⟨⟨Z952,(R Z7173 u16 16),Z952,Z952⟩,(R u103 Z2014 103),(R Z3073 u64 64),(R Z5301 u62 62)⟩,⟨⟨Z1169,(R Z7577 u64 64),Z1169,Z1169⟩,(R u48 Z2248 48),Z3491,(R Z5523 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5581 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1270 121),(R (R Z7704 u31 31) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u103 Z2438 103),Z3594⟩,⟨⟨Z334,Z5998,Z334,Z334⟩,Z1447,(R u117 Z2740 117),(R Z4244 u124 124)⟩,⟨⟨(R u78 Z635 78),(R Z6847 u64 64),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1818,(R u57 Z2927 57),(R Z4686 u62 62)⟩,⟨⟨(R u68 Z1006 68),(R Z7361 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u57 (R u42 Z2086 42) 57),(R (R Z3234 u31 31) u64 64),(R Z5357 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5685 u38 38) u45 45) u62 62),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1328,(R (R Z7790 u31 31) u64 64),Z1328,Z1328⟩,(R u121 (R u117 Z2551 117) 121),Z3756⟩,⟨⟨(R u68 Z379 68),(R Z6302 u16 16),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u86 (R u78 Z1534 78) 86),(R u117 Z2784 117),(R Z4306 u62 62)⟩,⟨⟨(R u15 Z716 15),(R Z6981 u64 64),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u68 Z1862 68),(R u121 Z2945 121),(R Z4726 u124 124)⟩,⟨⟨(R u117 Z1067 117),(R Z7434 u16 16),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2189,(R (R Z3314 u96 96) u112 112),(R Z5413 u62 62)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5812 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1372,Z2635,Z3830⟩,⟨⟨(R u78 Z478 78),(R Z6492 u64 64),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u32 Z1617 32),(R u117 Z2836 117),Z4398⟩,⟨⟨(R u86 Z895 86),(R Z7072 u16 16),(R u86 Z895 86),(R u86 Z895 86)⟩,(R Z1971 u110 110),(R u57 Z3010 57),(R (R Z5250 u38 38) u45 45)⟩,⟨⟨(R u86 Z1128 86),(R Z7474 u16 16),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2230,Z3376,(R (R Z5486 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5857 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1394,Z2698,Z3880⟩,⟨⟨(R u4 Z566 4),Z6606,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1760 u106 106),Z2895,(R Z4510 u38 38)⟩,⟨⟨Z964,(R Z7197 u16 16),Z964,Z964⟩,(R u103 Z2023 103),(R u57 (R u53 Z3116 53) 57),(R Z5307 u124 124)⟩,⟨⟨Z1182,(R (R Z7604 u31 31) u64 64),Z1182,Z1182⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3501,(R (R Z5530 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5586 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),(R Z7732 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2450 u79 79) u112 112),Z3613⟩,⟨⟨(R u4 Z346 4),Z6114,(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1473 u31 31),(R u117 Z2745 117),Z4252⟩,⟨⟨(R u78 Z681 78),(R Z6902 u16 16),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u4 Z1831 4),(R u121 Z2932 121),Z4696⟩,⟨⟨(R u68 Z1013 68),(R Z7399 u16 16),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u121 Z2126 121),Z3245,(R (R Z5361 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5699 u38 38) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1335,(R Z7811 u64 64),Z1335,Z1335⟩,Z2582,Z3764⟩,⟨⟨(R u65 Z415 65),(R Z6322 u16 16),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u86 Z1544 86),(R u117 (R u86 Z2788 86) 117),Z4346⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),(R (R Z7008 u31 31) u64 64),(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,Z1871,(R u57 Z2950 57),(R Z5200 u45 45)⟩,⟨⟨(R u86 Z1108 86),(R (R Z7443 u16 16) u64 64),(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2210,Z3337,(R Z5423 u45 45)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5823 u45 45),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1377,Z2659,Z3841⟩,⟨⟨Z517,Z6502,Z517,Z517⟩,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u117 (R u103 Z2846 103) 117),(R Z4416 u62 62)⟩,⟨⟨(R u86 Z908 86),(R Z7117 u64 64),(R u86 Z908 86),(R u86 Z908 86)⟩,(R Z1975 u110 110),(R u57 Z3015 57),(R Z5282 u124 124)⟩,⟨⟨(R Z1153 u31 31),(R Z7481 u16 16),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2236,Z3413,Z5499⟩⟩,⟨⟨⟨Z225,(R Z5861 u124 124),Z225,Z225⟩,(R u32 Z1407 32),(R Z2716 u124 124),Z3884⟩,⟨⟨(R u68 Z581 68),(R Z6626 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1764 u106 106),Z2902,(R Z4610 u124 124)⟩,⟨⟨Z969,(R Z7237 u64 64),Z969,Z969⟩,(R u103 Z2027 103),(R u121 (R u117 Z3148 117) 121),Z5313⟩,⟨⟨(R Z1205 u22 22),(R (R Z7659 u31 31) u64 64),(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2334,Z3564,(R Z5557 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5564 u45 45) u62 62),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1224 86),(R Z7681 u64 64),(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R Z2346 u110 110),Z3575⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z5866 u62 62) u124 124),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,Z1423,(R u53 Z2726 53),Z4196⟩,⟨⟨(R u68 Z590 68),(R Z6686 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u103 Z1796 103),Z2907,(R (R Z4642 u45 45) u62 62)⟩,⟨⟨(R u4 Z980 4),(R Z7286 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2053 u38 38) u39 39),Z3206,Z5326⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5677 u38 38) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1300,(R Z7758 u64 64),Z1300,Z1300⟩,(R (R u48 (R Z2479 u16 16) 48) u64 64),Z3620⟩,⟨⟨(R u68 Z366 68),(R Z6166 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1498,(R u117 Z2752 117),(R Z4268 u38 38)⟩,⟨⟨(R u78 Z692 78),(R (R Z6937 u16 16) u31 31),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u68 Z1848 68),(R u121 Z2938 121),Z4708⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z7422 u16 16) u64 64),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R u46 (R u42 Z2143 42) 46),Z3259,(R (R Z5394 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5706 u38 38) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1340,(R Z7852 u64 64),Z1340,Z1340⟩,Z2606,Z3789⟩,⟨⟨(R u65 Z428 65),Z6362,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1594,(R u53 Z2810 53),(R Z4360 u124 124)⟩,⟨⟨Z859,Z7029,Z859,Z859⟩,(R u117 (R u103 Z1909 103) 117),(R u121 Z2979 121),Z5217⟩,⟨⟨(R u86 Z1119 86),(R (R Z7452 u16 16) u64 64),(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2220,Z3353,(R Z5450 u38 38)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5833 u45 45) u62 62),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1387,Z2666,Z3861⟩,⟨⟨Z543,(R Z6534 u31 31),Z543,Z543⟩,(R u65 Z1698 65),(R Z2880 u64 64),(R Z4490 u38 38)⟩,⟨⟨Z941,(R (R Z7144 u31 31) u64 64),Z941,Z941⟩,(R u103 Z2008 103),(R u121 Z3040 121),Z5298⟩,⟨⟨Z1162,(R Z7511 u64 64),Z1162,Z1162⟩,Z2241,Z3465,(R (R Z5506 u62 62) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5578 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),Z7692,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u48 (R u15 Z2408 15) 48),Z3589⟩,⟨⟨(R Z304 u39 39),(R Z5870 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,(R Z1444 u124 124),(R u117 Z2737 117),Z4238⟩,⟨⟨(R u78 Z632 78),(R Z6763 u64 64),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1805,Z2911,Z4678⟩,⟨⟨(R u68 Z999 68),(R (R Z7306 u16 16) u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u103 Z2066 103),Z3211,(R Z5338 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5682 u38 38) u45 45),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1311,(R (R Z7786 u31 31) u64 64),Z1311,Z1311⟩,(R u121 (R u117 Z2538 117) 121),Z3710⟩,⟨⟨(R u68 Z373 68),(R Z6230 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u86 Z1531 86),(R u117 Z2781 117),Z4298⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z6945 u16 16) u64 64),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u68 Z1857 68),(R u121 Z2942 121),Z4720⟩,⟨⟨(R u117 Z1062 117),(R Z7429 u16 16),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u46 (R u42 Z2154 42) 46),(R (R Z3311 u112 112) u124 124),Z5408⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5808 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1364 u31 31),Z2611,Z3827⟩,⟨⟨Z440,Z6418,Z440,Z440⟩,(R (R Z1602 u79 79) u96 96),(R u117 Z2833 117),Z4368⟩,⟨⟨Z888,(R Z7068 u16 16),Z888,Z888⟩,(R u117 Z1917 117),(R u57 Z3001 57),(R Z5233 u62 62)⟩,⟨⟨(R u86 Z1125 86),(R (R (R Z7460 u16 16) u31 31) u64 64),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2225,Z3372,(R Z5479 u62 62)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5853,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1391,Z2677,Z3866⟩,⟨⟨(R u4 Z548 4),(R Z6594 u31 31),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1712,Z2891,(R (R Z4504 u38 38) u124 124)⟩,⟨⟨Z956,(R Z7190 u16 16),Z956,Z956⟩,(R u103 Z2016 103),(R Z3074 u64 64),Z5303⟩,⟨⟨Z1177,Z7583,Z1177,Z1177⟩,(R u48 (R u42 Z2254 42) 48),Z3493,(R (R Z5524 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5582 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1271 121),Z7707,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2439,Z3596⟩,⟨⟨(R u4 Z335 4),Z6070,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1453,(R u117 Z2741 117),(R Z4246 u62 62)⟩,⟨⟨(R Z651 u79 79),(R (R Z6855 u31 31) u64 64),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u4 Z1822 4),(R u57 Z2929 57),(R Z4688 u62 62)⟩,⟨⟨(R u68 Z1008 68),(R Z7365 u31 31),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 Z2121 121),(R (R Z3235 u31 31) u64 64),(R Z5358 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5686 u38 38) u45 45),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1329,(R (R Z7795 u31 31) u64 64),Z1329,Z1329⟩,Z2560,Z3760⟩,⟨⟨Z387,(R Z6306 u16 16),Z387,Z387⟩,(R u86 Z1535 86),(R u117 Z2785 117),(R Z4308 u62 62)⟩,⟨⟨(R u15 Z718 15),(R Z6991 u64 64),(R u15 Z718 15),(R u15 Z718 15)⟩,(R u68 Z1863 68),Z2946,(R Z4728 u124 124)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7435 u16 16) u31 31),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2194,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z5415 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5814 u62 62) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1373,Z2646,Z3833⟩,⟨⟨(R Z490 u106 106),Z6493,(R Z490 u106 106),(R Z490 u106 106)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u117 Z2843 117),Z4406⟩,⟨⟨(R u86 Z897 86),(R Z7079 u16 16),(R u86 Z897 86),(R u86 Z897 86)⟩,(R Z1972 u110 110),(R u57 Z3011 57),(R (R Z5255 u38 38) u124 124)⟩,⟨⟨Z1129,(R Z7476 u16 16),Z1129,Z1129⟩,Z2232,Z3380,(R Z5487 u45 45)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5858 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u32 Z1395 32),(R Z2713 u124 124),Z3881⟩,⟨⟨(R u68 Z574 68),Z6610,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1761,Z2897,(R Z4512 u38 38)⟩,⟨⟨Z966,(R Z7199 u16 16),Z966,Z966⟩,(R u103 Z2024 103),(R u57 (R u53 Z3123 53) 57),(R Z5308 u62 62)⟩,⟨⟨(R u32 Z1191 32),(R Z7626 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R Z2292 u106 106) u124 124),Z3505,(R Z5531 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5672 u38 38) u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R Z7739 u31 31),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u48 (R u46 Z2455 46) 48),Z3614⟩,⟨⟨(R u4 Z347 4),Z6126,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1485,(R u117 Z2747 117),Z4254⟩,⟨⟨(R u78 Z683 78),(R Z6916 u64 64),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u4 Z1834 4),(R u121 Z2933 121),(R Z4698 u124 124)⟩,⟨⟨(R u68 Z1015 68),(R Z7400 u16 16),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2128 121),Z3246,(R Z5388 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5700 u38 38) u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1336,(R Z7836 u64 64),Z1336,Z1336⟩,Z2585,Z3775⟩,⟨⟨(R u65 Z418 65),(R Z6342 u16 16),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u78 Z1545 78),(R u117 (R u86 Z2789 86) 117),Z4352⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z7015 u64 64),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u117 (R u103 Z1900 103) 117),(R u57 (R u42 Z2954 42) 57),(R Z5206 u62 62)⟩,⟨⟨(R u86 Z1113 86),(R (R Z7444 u16 16) u31 31),(R u86 Z1113 86),(R u86 Z1113 86)⟩,Z2212,Z3339,Z5426⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5826 u45 45) u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1379,Z2660,Z3854⟩,⟨⟨Z529,Z6513,Z529,Z529⟩,(R u1 Z1663 1),(R u117 Z2847 117),Z4418⟩,⟨⟨Z914,Z7120,Z914,Z914⟩,(R Z1976 u110 110),(R u121 Z3036 121),(R Z5283 u62 62)⟩,⟨⟨Z1156,(R (R Z7482 u16 16) u64 64),Z1156,Z1156⟩,Z2237,Z3415,(R Z5501 u62 62)⟩⟩,⟨⟨⟨(R (R Z250 u14 14) u38 38),(R Z5862 u62 62),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,(R u32 Z1412 32),(R Z2717 u124 124),Z3885⟩,⟨⟨(R u68 Z583 68),Z6633,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1765,Z2903,(R Z4614 u62 62)⟩,⟨⟨Z970,(R Z7256 u64 64),Z970,Z970⟩,(R u103 Z2028 103),(R u121 (R u117 Z3149 117) 121),(R Z5315 u38 38)⟩,⟨⟨(R u86 Z1209 86),(R Z7666 u64 64),(R u86 Z1209 86),(R u86 Z1209 86)⟩,Z2336,Z3566,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5565 u45 45),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1233 u96 96),(R Z7686 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2347,Z3577⟩,⟨⟨(R u78 Z269 78),(R Z5867 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,(R Z1441 u96 96),(R u53 Z2729 53),Z4198⟩,⟨⟨(R u68 Z592 68),(R Z6710 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1799,Z2908,(R (R Z4644 u45 45) u62 62)⟩,⟨⟨(R u4 Z984 4),(R (R Z7298 u16 16) u31 31),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u103 Z2057 103),(R Z3207 u110 110),(R Z5328 u38 38)⟩⟩,⟨⟨⟨Z35,(R (R Z5678 u38 38) u62 62),Z35,Z35⟩,⟨Z1302,(R Z7762 u64 64),Z1302,Z1302⟩,Z2507,Z3642⟩,⟨⟨(R u68 Z367 68),Z6194,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1500,Z2753,(R Z4282 u45 45)⟩,⟨⟨(R u78 Z699 78),(R Z6941 u16 16),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u68 Z1851 68),(R u121 Z2939 121),(R Z4710 u124 124)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z7423 u16 16),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R u46 (R u42 Z2147 42) 46),Z3261,(R (R Z5395 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5707 u38 38) u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1341,Z2607,Z3803⟩,⟨⟨(R u65 Z430 65),Z6370,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1597,(R u53 Z2817 53),(R Z4362 u62 62)⟩,⟨⟨Z864,(R Z7030 u64 64),Z864,Z864⟩,(R u117 (R u103 Z1911 103) 117),(R u121 Z2981 121),(R Z5219 u124 124)⟩,⟨⟨(R u86 Z1121 86),(R (R Z7455 u16 16) u31 31),(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z2221,Z3355,(R (R Z5451 u38 38) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5835 u45 45) u62 62) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1388,Z2667,Z3862⟩,⟨⟨(R Z544 u79 79),Z6538,(R Z544 u79 79),(R Z544 u79 79)⟩,(R u65 Z1700 65),(R Z2881 u64 64),(R Z4496 u38 38)⟩,⟨⟨Z942,Z7165,Z942,Z942⟩,(R u103 Z2010 103),(R u121 Z3041 121),Z5299⟩,⟨⟨Z1163,(R Z7521 u64 64),Z1163,Z1163⟩,(R u48 (R u42 Z2243 42) 48),Z3488,(R Z5507 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5579 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1265 121),(R Z7696 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u48 (R u15 Z2411 15) 48),Z3591⟩,⟨⟨(R u103 Z317 103),(R Z5871 u62 62),(R u103 Z317 103),(R u103 Z317 103)⟩,(R (R Z1445 u96 96) u124 124),(R u117 Z2738 117),Z4240⟩,⟨⟨(R u78 Z633 78),(R (R Z6792 u16 16) u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u103 Z1808 103),(R u57 Z2918 57),(R Z4682 u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z7342 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2082 u112 112),(R Z3232 u64 64),(R Z5354 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5683 u38 38) u45 45),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1317,(R Z7788 u31 31),Z1317,Z1317⟩,(R u121 (R u117 Z2544 117) 121),Z3716⟩,⟨⟨(R u68 Z377 68),Z6262,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u78 Z1532 78),(R u117 Z2782 117),(R Z4302 u124 124)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z6958 u64 64),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u68 Z1859 68),(R u121 Z2943 121),(R (R Z4722 u62 62) u124 124)⟩,⟨⟨(R u117 Z1064 117),(R Z7431 u16 16),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u46 (R u42 Z2155 42) 46),(R (R Z3312 u96 96) u124 124),(R Z5410 u62 62)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5809 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1368,Z2623,Z3828⟩,⟨⟨(R Z461 u14 14),(R Z6446 u64 64),(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R Z1603 u79 79) u96 96),(R u117 Z2834 117),(R Z4376 u38 38)⟩,⟨⟨(R u86 Z891 86),(R Z7070 u16 16),(R u86 Z891 86),(R u86 Z891 86)⟩,Z1954,(R u57 Z3002 57),Z5234⟩,⟨⟨(R u86 Z1126 86),(R (R Z7467 u16 16) u64 64),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2226,Z3373,(R Z5482 u45 45)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5855 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1392,Z2680,Z3868⟩,⟨⟨(R u4 Z560 4),(R (R Z6600 u31 31) u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u42 Z1726 42),Z2893,(R (R Z4506 u38 38) u62 62)⟩,⟨⟨Z958,(R Z7191 u16 16),Z958,Z958⟩,(R u103 Z2018 103),(R Z3075 u64 64),(R Z5304 u124 124)⟩,⟨⟨Z1178,(R Z7587 u64 64),Z1178,Z1178⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3498,(R Z5527 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5584 u62 62) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1274 121),(R Z7711 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u103 Z2441 103),Z3601⟩,⟨⟨(R u4 Z340 4),(R Z6098 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1469 u31 31),(R u117 Z2742 117),(R Z4248 u62 62)⟩,⟨⟨(R u78 Z679 78),(R Z6877 u64 64),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u4 Z1825 4),(R u121 Z2930 121),Z4692⟩,⟨⟨(R u68 Z1010 68),(R (R Z7369 u31 31) u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u121 Z2123 121),Z3243,(R Z5359 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5696 u38 38) u62 62),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1330,(R (R Z7796 u31 31) u64 64),Z1330,Z1330⟩,Z2576,Z3762⟩,⟨⟨(R u1 Z389 1),(R Z6310 u16 16),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u78 Z1536 78),(R u117 (R u86 Z2786 86) 117),Z4310⟩,⟨⟨(R u15 Z720 15),(R Z7000 u64 64),(R u15 Z720 15),(R u15 Z720 15)⟩,(R u68 Z1864 68),(R u57 Z2948 57),(R Z4730 u62 62)⟩,⟨⟨(R u86 Z1103 86),(R Z7439 u16 16),(R u86 Z1103 86),(R u86 Z1103 86)⟩,Z2198,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z5416 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5815 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1374,Z2647,Z3835⟩,⟨⟨Z493,Z6494,Z493,Z493⟩,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u117 (R u103 Z2844 103) 117),(R Z4410 u124 124)⟩,⟨⟨(R u86 Z901 86),(R (R Z7081 u16 16) u64 64),(R u86 Z901 86),(R u86 Z901 86)⟩,Z1973,(R u57 Z3012 57),(R (R Z5256 u38 38) u62 62)⟩,⟨⟨Z1135,(R (R Z7478 u16 16) u64 64),Z1135,Z1135⟩,Z2233,Z3382,Z5495⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5859,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1398,(R Z2714 u124 124),Z3882⟩,⟨⟨(R u68 Z577 68),Z6618,(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1762 u106 106),Z2899,Z4606⟩,⟨⟨Z967,(R Z7200 u16 16),Z967,Z967⟩,(R u103 Z2025 103),(R u121 (R u117 Z3136 117) 121),(R (R Z5310 u62 62) u124 124)⟩,⟨⟨(R u32 Z1200 32),(R Z7642 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2293 u112 112) u124 124),Z3540,Z5554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5674 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R (R Z7740 u31 31) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u48 (R u46 Z2456 46) 48),Z3615⟩,⟨⟨(R u4 Z353 4),Z6130,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1495,(R u117 Z2748 117),Z4258⟩,⟨⟨(R u78 Z686 78),(R Z6917 u16 16),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u4 Z1836 4),(R u121 Z2934 121),(R Z4702 u62 62)⟩,⟨⟨(R u68 Z1016 68),(R Z7401 u16 16),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2131 u106 106),Z3247,Z5389⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5702 u38 38) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1337,(R Z7841 u64 64),Z1337,Z1337⟩,Z2600,Z3776⟩,⟨⟨(R u65 Z422 65),(R (R Z6346 u16 16) u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u86 (R u78 Z1546 78) 86),Z2806,Z4354⟩,⟨⟨(R u1 Z814 1),(R Z7021 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1903 117),(R u57 Z2955 57),Z5207⟩,⟨⟨(R u86 Z1114 86),(R Z7447 u16 16),(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2216,Z3341,(R Z5429 u62 62)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5828 u45 45),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1381,Z2661,Z3858⟩,⟨⟨Z535,(R Z6529 u64 64),Z535,Z535⟩,(R u65 Z1689 65),(R u117 (R u103 Z2848 103) 117),(R Z4480 u38 38)⟩,⟨⟨Z917,Z7123,Z917,Z917⟩,(R u103 Z2004 103),(R u121 Z3037 121),(R Z5286 u45 45)⟩,⟨⟨Z1157,(R Z7486 u16 16),Z1157,Z1157⟩,Z2238,Z3417,(R Z5503 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R Z5863 u124 124),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,(R u32 Z1413 32),(R Z2718 u124 124),Z3886⟩,⟨⟨(R u68 Z586 68),Z6666,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1773,Z2904,(R Z4616 u62 62)⟩,⟨⟨(R u4 Z973 4),(R Z7260 u31 31),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u103 Z2029 103),Z3197,(R Z5319 u45 45)⟩,⟨⟨(R u86 Z1211 86),(R Z7672 u64 64),(R u86 Z1211 86),(R u86 Z1211 86)⟩,(R Z2342 u110 110),Z3568,(R Z5560 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5575 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),(R Z7687 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2401,Z3581⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z5868 u62 62),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R (R Z1442 u96 96) u124 124),(R u53 Z2732 53),(R Z4224 u45 45)⟩,⟨⟨Z599,(R Z6712 u64 64),Z599,Z599⟩,(R u103 Z1802 103),Z2909,(R Z4648 u45 45)⟩,⟨⟨(R u4 Z987 4),(R Z7302 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u103 Z2059 103),(R Z3208 u110 110),(R Z5332 u45 45)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5679 u38 38),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1305,(R Z7767 u64 64),Z1305,Z1305⟩,(R u57 (R u53 Z2512 53) 57),Z3651⟩,⟨⟨(R u68 Z371 68),(R Z6198 u31 31),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 Z1501 32),(R u53 Z2754 53),(R Z4284 u45 45)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z6943 u16 16),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R u68 Z1853 68),(R u121 Z2940 121),(R Z4712 u124 124)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z7425 u16 16) u31 31),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R u46 (R u42 Z2149 42) 46),Z3263,(R Z5396 u45 45)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5794 u45 45) u62 62),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1349,Z2608,Z3823⟩,⟨⟨(R u65 Z431 65),Z6410,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1600 u79 79) u96 96),(R u53 Z2819 53),(R Z4364 u62 62)⟩,⟨⟨(R Z885 u22 22),(R Z7035 u64 64),(R Z885 u22 22),(R Z885 u22 22)⟩,(R u117 (R u103 Z1913 103) 117),Z2999,(R Z5220 u62 62)⟩,⟨⟨(R u86 Z1123 86),(R (R Z7456 u16 16) u31 31),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2222,Z3357,(R (R Z5452 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5836 u45 45) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1389,Z2668,Z3863⟩,⟨⟨(R Z545 u79 79),(R Z6568 u64 64),(R Z545 u79 79),(R Z545 u79 79)⟩,(R u65 Z1703 65),(R Z2884 u64 64),(R Z4500 u38 38)⟩,⟨⟨Z948,(R Z7166 u64 64),Z948,Z948⟩,(R u103 Z2012 103),Z3072,(R Z5300 u124 124)⟩,⟨⟨Z1164,(R Z7530 u64 64),Z1164,Z1164⟩,(R u42 Z2245 42),Z3489,(R Z5508 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5580,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1268 121),(R Z7700 u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u15 Z2420 15),Z3593⟩,⟨⟨(R Z328 u79 79),(R (R Z5872 u62 62) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,(R (R Z1446 u96 96) u124 124),(R u117 Z2739 117),(R Z4242 u124 124)⟩,⟨⟨(R u78 Z634 78),(R Z6828 u64 64),(R u78 Z634 78),(R u78 Z634 78)⟩,Z1815,(R u57 Z2920 57),(R Z4683 u124 124)⟩,⟨⟨(R u68 Z1004 68),Z7357,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2083,(R (R Z3233 u31 31) u64 64),(R (R Z5355 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5684 u38 38) u45 45) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1325,(R Z7789 u31 31),Z1325,Z1325⟩,(R u121 (R u117 Z2550 117) 121),Z3719⟩,⟨⟨(R u68 Z378 68),(R Z6298 u16 16),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1533,(R u117 (R u86 Z2783 86) 117),(R Z4303 u124 124)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z6970 u64 64),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,(R u68 Z1860 68),(R u121 Z2944 121),(R (R Z4724 u62 62) u124 124)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7433 u16 16) u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u42 Z2160 42),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z5412 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5811 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1370,Z2634,Z3829⟩,⟨⟨(R u78 Z472 78),Z6462,(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R Z1604 u79 79) u96 96),(R u117 (R u103 Z2835 103) 117),Z4386⟩,⟨⟨Z892,(R Z7071 u16 16),Z892,Z892⟩,Z1966,(R u57 Z3003 57),(R Z5249 u38 38)⟩,⟨⟨(R u86 Z1127 86),(R (R Z7473 u16 16) u64 64),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2228,Z3375,(R Z5484 u45 45)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5856,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1393,Z2693,Z3875⟩,⟨⟨(R u4 Z561 4),Z6602,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1744,Z2894,(R (R Z4508 u38 38) u62 62)⟩,⟨⟨Z961,(R (R Z7193 u16 16) u31 31),Z961,Z961⟩,(R u103 Z2021 103),(R Z3078 u64 64),(R Z5305 u62 62)⟩,⟨⟨Z1181,(R Z7596 u64 64),Z1181,Z1181⟩,(R (R Z2290 u106 106) u112 112),Z3500,(R (R Z5529 u38 38) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5585 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),(R Z7726 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u103 Z2444 103),Z3602⟩,⟨⟨(R u4 Z341 4),(R Z6100 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1470 u31 31),(R u117 Z2744 117),Z4250⟩,⟨⟨(R u78 Z680 78),(R Z6900 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u4 Z1828 4),(R u121 Z2931 121),Z4694⟩,⟨⟨(R u68 Z1012 68),(R Z7391 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u121 Z2125 121),Z3244,(R (R Z5360 u38 38) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5698 u38 38),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1334,Z7810,Z1334,Z1334⟩,Z2581,Z3763⟩,⟨⟨(R u1 Z392 1),(R Z6318 u16 16),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u86 (R u78 Z1543 78) 86),(R u117 Z2787 117),Z4312⟩,⟨⟨(R u15 Z723 15),(R Z7004 u31 31),(R u15 Z723 15),(R u15 Z723 15)⟩,Z1865,(R u57 (R u42 Z2949 42) 57),(R Z4732 u62 62)⟩,⟨⟨(R u86 Z1105 86),(R Z7441 u16 16),(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2207,Z3331,(R Z5417 u62 62)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5816 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1375,Z2649,Z3837⟩,⟨⟨(R u15 Z512 15),(R Z6498 u31 31),(R u15 Z512 15),(R u15 Z512 15)⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u117 Z2845 117),(R Z4414 u62 62)⟩,⟨⟨Z905,(R Z7094 u64 64),Z905,Z905⟩,(R Z1974 u110 110),(R u57 Z3014 57),Z5280⟩,⟨⟨(R Z1151 u31 31),(R Z7480 u16 16),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2235,Z3412,(R Z5497 u62 62)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5860 u62 62) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u32 Z1401 32),Z2715,Z3883⟩,⟨⟨(R u68 Z580 68),Z6622,(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1763 u106 106),Z2901,Z4608⟩,⟨⟨Z968,(R (R Z7201 u16 16) u64 64),Z968,Z968⟩,(R u103 Z2026 103),(R u121 (R u117 Z3142 117) 121),(R Z5312 u62 62)⟩,⟨⟨(R u32 Z1202 32),(R Z7651 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3550,Z5555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5675 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,(R Z7747 u64 64),Z1288,Z1288⟩,(R u48 Z2459 48),Z3616⟩,⟨⟨(R u68 Z361 68),Z6138,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1496,(R u117 Z2750 117),Z4260⟩,⟨⟨(R u78 Z689 78),(R Z6934 u16 16),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u4 Z1837 4),(R u121 Z2936 121),(R Z4704 u62 62)⟩,⟨⟨Z1023,(R (R Z7410 u16 16) u64 64),Z1023,Z1023⟩,(R u42 Z2140 42),Z3256,(R Z5391 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5703 u38 38) u62 62),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1338,(R Z7847 u64 64),Z1338,Z1338⟩,Z2601,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z6348 u16 16) u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1590,(R u53 Z2807 53),Z4356⟩,⟨⟨(R u65 Z840 65),(R Z7026 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1905 117),(R u57 (R u42 Z2956 42) 57),Z5213⟩,⟨⟨(R u86 Z1115 86),(R Z7448 u16 16),(R u86 Z1115 86),(R u86 Z1115 86)⟩,Z2217,Z3351,(R Z5445 u38 38)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5830 u45 45) u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1384,Z2662,Z3859⟩,⟨⟨(R Z540 u79 79),(R Z6530 u64 64),(R Z540 u79 79),(R Z540 u79 79)⟩,(R u65 Z1692 65),Z2859,(R (R Z4482 u38 38) u45 45)⟩,⟨⟨Z935,(R Z7127 u64 64),Z935,Z935⟩,(R u103 Z2005 103),(R u121 Z3038 121),(R Z5288 u45 45)⟩,⟨⟨Z1160,(R (R Z7487 u16 16) u64 64),Z1160,Z1160⟩,Z2239,Z3422,(R Z5504 u62 62)⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),(R Z5864 u62 62),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,Z1418,(R u53 Z2721 53),Z3911⟩,⟨⟨(R u68 Z587 68),Z6677,(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1787 u39 39),Z2905,(R Z4632 u45 45)⟩,⟨⟨(R u4 Z976 4),(R (R Z7264 u31 31) u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2030,Z3199,Z5323⟩,⟨⟨(R u86 Z1212 86),(R Z7677 u64 64),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R Z2344 u110 110),Z3570,(R Z5561 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17729 ok17729)
