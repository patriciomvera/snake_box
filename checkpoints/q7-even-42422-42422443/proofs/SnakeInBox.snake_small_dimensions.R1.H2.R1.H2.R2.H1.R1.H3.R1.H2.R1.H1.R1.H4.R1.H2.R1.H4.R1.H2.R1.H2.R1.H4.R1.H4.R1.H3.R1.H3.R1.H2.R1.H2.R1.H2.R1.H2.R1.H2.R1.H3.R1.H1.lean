import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s36338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178809) (lf 140750240350240) (lf 90117)) (node (lf 1035923583082487942) (lf 1080989263955099748) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 981902372551442516) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 1022438076188426328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646737) (lf 3391851) (lf 8191291214212866113584) (lf 1646737)) (node (lf 11142328842871013425166) (lf 8855419035764380090414) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1974481) (lf 9372026978707803340900) (lf 1974481) (lf 1974481)) (node (lf 16175194343) (lf 7969714093854136991758) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 837768495797583924) (lf 8560262135479863541828) (lf 14161240211)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1022439171136667668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1153035863748902932) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378005) (lf 117661435486294) (lf 14832378005) (lf 14832378005)) (node (lf 1548469) (lf 1144026468021420090) (lf 1548469) (lf 1548469)) (node (lf 14966988961) (lf 1022418282294476848) (lf 14966988961) (lf 14966988961)) (node (lf 141304359002353) (lf 6789122479731647971354) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1138823) (lf 3522881) (lf 1153043561135718432) (lf 1138823)) (node (lf 15637749927) (lf 1135039056419192944) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1135032458745249876) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 7231790286609372577804) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 972881985465417784) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 963869282075590708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 1022399588180606988) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 8560117990604973473806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 83573018345606) (lf 1135006071204577332) (lf 1153049062720471132) (lf 83573018345606)) (node (lf 11437512781245968695318) (lf 117661435084854) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961242) (lf 1044959918186889238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 6936696430122569564182) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612443) (lf 139651668025470) (lf 6375612443) (lf 6375612443)) (node (lf 175925887369248) (lf 9298140900131284402234) (lf 175925887369248) (lf 175925887369248)) (node (lf 1153043564894748832) (lf 104465953480760) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3227913) (lf 7969822186842263846938) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3342673) (lf 1153022670817132582) (lf 1220741)) (node (lf 1400971) (lf 95663149203502) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132620) (lf 8486529212276024311894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 1153024868095590412) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3441023) (lf 1153035866164822072) (lf 2214731791)) (node (lf 1466419) (lf 9371783757939645825076) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1022398488803180558) (lf 64327672045589) (lf 64327672045589)) (node (lf 958547) (lf 5903633724897170210836) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 131950455947318) (lf 10805780631) (lf 10805780631)) (node (lf 12416614568) (lf 981902372551442486) (lf 12416614568) (lf 12416614568)) (node (lf 14832853197) (lf 828750299010629664) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 7674638250666331865110) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 8053751815) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 131955086458964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132901) (lf 1022425979681292348) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293461) (lf 6789140497428692369440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3440987) (lf 7305757426680649449520) (lf 335889)) (node (lf 15906250893) (lf 112161863958574) (lf 15906250893) (lf 15906250893)) (node (lf 16040845455) (lf 9371972930014716657754) (lf 16040845455) (lf 16040845455)) (node (lf 16980517101) (lf 8117243010447808053262) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 963865986829303854) (lf 1153030368875036732) (lf 14026940557)) (node (lf 1482805) (lf 1135006070466052148) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1044959917650018318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 7231916391796985692180) (lf 2056419) (lf 2056419))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 1135033558256894006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587355) (lf 1022424878559035428) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884832141422) (lf 140750240268310) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12148088997) (lf 117656804851798) (lf 12148088997) (lf 12148088997)) (node (lf 127008023060679) (lf 1144034165810774106) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 1022431477776384068) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 855785095008026656) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3440955) (lf 8560181050895361425440) (lf 548871)) (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 117655797940308) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 140752723837016) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767374980) (lf 3408241) (lf 1153042462697816112) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1026916380605972526) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1080990362460094566) (lf 14027432081) (lf 14027432081)) (node (lf 17114718439) (lf 1153009475066789902) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 98964972666932) (lf 1153035867104346182) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 1080962874669400116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882073) (lf 1022405086409916438) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 5903651740395191353366) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684796045) (lf 126457528492134) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866543) (lf 102262635135034) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832836769) (lf 1130506872374657072) (lf 14832836769) (lf 14832836769)) (node (lf 141304291885296) (lf 8191075029336124031002) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1153018272636338212) (lf 1204363)) (node (lf 12416589993) (lf 1144046255204073479) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1135033558256894036) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 1153003977374351372) (lf 892971) (lf 892971))) (node (node (lf 147335631970308) (lf 3187075) (lf 140750240546872) (lf 147335631970308)) (node (lf 3288719377) (lf 1080962874132054068) (lf 3288719377) (lf 3288719377)) (node (lf 981902380672499858) (lf 1022408384273760268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057856689) (lf 140750240202766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 102263641554998) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 131955086458934) (lf 3825655861) (lf 3825655861)) (node (lf 122610379350227) (lf 1022413882771505178) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528305946681) (lf 7674566193072293806102) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1812127759) (lf 117656804573268) (lf 1812127759) (lf 1812127759)) (node (lf 13356277955) (lf 9298185936127558189114) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 1022431476971077688) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 1153024869035114522) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3408215) (lf 1153049059096592422) (lf 122887)) (node (lf 12550758539) (lf 95665565122606) (lf 12550758539) (lf 12550758539)) (node (lf 14966989003) (lf 8855473100950141190230) (lf 14966989003) (lf 14966989003)) (node (lf 1958059) (lf 1153049057351761932) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 13691314181) (lf 1153040264211398712) (lf 3288473613)) (node (lf 3959873587) (lf 1026932877306921012) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1022407284896333838) (lf 48934106587207) (lf 48934106587207)) (node (lf 974899) (lf 6789095454835348815892) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 138546787041285) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 1144031961552699446) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353243) (lf 1022424878290599968) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 6936804516513626652694) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532131) (lf 138546787287047) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 981902380201885782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705543946405) (lf 1044959920737026108) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 855775199403229216) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3195229) (lf 8191201142220318539824) (lf 598057)) (node (lf 15906349197) (lf 981880382318870574) (lf 15906349197) (lf 15906349197)) (node (lf 1071978771065159822) (lf 9371981937213971415130) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676941) (lf 5903651735997144842254) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1080959577141149742) (lf 1153043563014766652) (lf 1204243)) (node (lf 33538930286613) (lf 963869284357554228) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1022405086275698708) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 6936804515414115024916) (lf 1859763) (lf 1859763))) (node (node (lf 10805797013) (lf 1080966174076698682) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 1144046255204073526) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 1044959919126413348) (lf 14967070935) (lf 14967070935)) (node (lf 141304358953199) (lf 1153030366324899862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1368103) (lf 1026940570734198874) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1135032464114155620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1044959921273897028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 8117396142730743578656) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3244349) (lf 8560226086891635212320) (lf 286739)) (node (lf 3825541157) (lf 1080990363466727526) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1035947767908483156) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404901) (lf 140752723869788) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812062219) (lf 3359091) (lf 7231970454783723536440) (lf 1812062219)) (node (lf 131404458762415) (lf 9298239972726016966702) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1144040757646000230) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 6936768483318561112078) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645284720644) (lf 981883683739484212) (lf 1153040265822011472) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 9372080995515052818484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 1022420479572934678) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 855768601662275606) (lf 8121147495) (lf 8121147495))) (node (node (lf 846764701211852940) (lf 131955086647408) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139650796044462) (lf 8412679170193105797178) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248755921) (lf 1022435874480783408) (lf 17248755921) (lf 17248755921)) (node (lf 3260675) (lf 6936768489915630878746) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3211591) (lf 6789194543922755797030) (lf 1597587)) (node (lf 3154468899) (lf 139646903238776) (lf 3154468899) (lf 3154468899)) (node (lf 112713566560397) (lf 1144046255204073556) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 8191075021639542636556) (lf 909355) (lf 909355))) (node (node (lf 13758505101) (lf 3416479) (lf 8560172056890246201400) (lf 13758505101)) (node (lf 11879702697) (lf 918836590645035060) (lf 11879702697) (lf 11879702697)) (node (lf 51132995625029) (lf 1022424876948422668) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419117745) (lf 8191327224318187470862) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972893719) (lf 9060384822) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136297) (lf 117653516222518) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 1022431474957811738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466033208) (lf 8560009908611962896406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288081172622163990) (lf 125351037140997) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 14161600707) (lf 9372026955618059157562) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 999900278990553144) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 8191291202118238208026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3178841) (lf 7674674293757002055728) (lf 1171591)) (node (lf 12684976293) (lf 8043618181331607306286) (lf 12684976293) (lf 12684976293)) (node (lf 14027382927) (lf 9372026971011221946454) (lf 14027382927) (lf 14027382927)) (node (lf 2056363) (lf 5682272792713718054926) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 95666571755566) (lf 1153043562746331192) (lf 5436219409)) (node (lf 3959840787) (lf 1135019268364009524) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1022420479036063758) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 6936696429023057936404) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 139646432886789) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446281258) (lf 119854821228598) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16980353229) (lf 1022438072430329888) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 8191183113528157863958) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013854883) (lf 139646433132551) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 117661435363414) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 124807724646468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178789) (lf 7231916398394055458848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3424613) (lf 990896383438061616) (lf 1384583)) (node (lf 1062952877965000844) (lf 1135002771931168814) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 184725470322760) (lf 1135026961187274842) (lf 184725470322760) (lf 184725470322760)) (node (lf 1941709) (lf 8191048001141289992206) (lf 1941709) (lf 1941709))) (node (node (lf 10134659219) (lf 1135002772669693998) (lf 999906882167226436) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 8855419039062914973748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1022418280415428628) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 7969822183543728963604) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094669) (lf 1135009369739460666) (lf 10403094669) (lf 10403094669)) (node (lf 8389107765) (lf 112162668970042) (lf 8389107765) (lf 8389107765)) (node (lf 14967087321) (lf 1022420480646676518) (lf 14967087321) (lf 14967087321)) (node (lf 141304358887615) (lf 8191327228716233981974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811084653856798556166) (lf 119855693889626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1135033563625783398) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 1022438074980466758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 7674692299359418548256) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8191345248612301635616) (lf 1138821)) (node (lf 7046897705) (lf 1144040758115811430) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 1144034160575987796) (lf 6107521091) (lf 6107521091)) (node (lf 8855486620552901755048) (lf 5903597691702104670220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3252619) (lf 8191201146618365050936) (lf 11476787339)) (node (lf 105015105904783) (lf 9372080992216517935150) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839151123) (lf 9372081028500401651824) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510992464) (lf 6936804512115580141582) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 1080962875676033076) (lf 8191345279398627213400) (lf 1237015)) (node (lf 31339772698647) (lf 102262634922038) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1022431474689376278) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 8559982887014198624278) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282450497676) (lf 138552156397692) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4094042145) (lf 9371909862027747311674) (lf 4094042145) (lf 4094042145)) (node (lf 1153043565163249872) (lf 140752723509296) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 3547567) (lf 8560081968405024210970) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3342663) (lf 6936804525309719674918) (lf 172037)) (node (lf 3959775243) (lf 810743596075876398) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 8855419057754612645974) (lf 121509793800333) (lf 121509793800333)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443))) (node (node (lf 11745239183) (lf 3539325) (lf 8191246182614638837816) (lf 11745239183)) (node (lf 132503030849681) (lf 8412553066105004310580) (lf 132503030849681) (lf 132503030849681)) (node (lf 51133264076821) (lf 1022438071088152588) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464107209818288) (lf 1153042460416114702) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825475609) (lf 119855827861558) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119913) (lf 131948912214070) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 140752723329050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 6789194535126662774806) (lf 1040507) (lf 1040507))) (node (node (lf 270361) (lf 131948912214021) (lf 270361) (lf 270361)) (node (lf 55531042021443) (lf 117661435084884) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 140752723574840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 1153042461221421082) (lf 3178773) (lf 3178773)))) (node (node (node (lf 139271) (lf 3293529) (lf 8560118009296671146032) (lf 139271)) (node (lf 11879620749) (lf 963882482120966190) (lf 11879620749) (lf 11879620749)) (node (lf 13624729743) (lf 8486529214475047567450) (lf 13624729743) (lf 13624729743)) (node (lf 7584194661) (lf 6936651389728249266190) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 112161863352327) (lf 990896384243367996) (lf 11879456911)) (node (lf 12148170899) (lf 1026919677798547508) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1022431474152505358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 1153009475469443092) (lf 2007219) (lf 2007219))) (node (node (lf 6107127819) (lf 112162669371450) (lf 6107127819) (lf 6107127819)) (node (lf 11585104749883086422042) (lf 125352379449398) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604059) (lf 1022408385884373028) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513899808129212) (lf 1153024868766679062) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348921001831055364) (lf 1026938371845161046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736542807803314182) (lf 1035947774753685594) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 124809469476958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 8191147090228696973344) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3424615) (lf 8191237171017337569328) (lf 1384581)) (node (lf 26941189349415) (lf 963865985822670894) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513271052884049936) (lf 9298194966416557129828) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7584210991) (lf 6936696425724523053070) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 98964972421172) (lf 140752388079710) (lf 10403111059)) (node (lf 101716973740181) (lf 8486529193584326639668) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1022425976996937748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 1153022669609173012) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832328845) (lf 13690896391) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021045) (lf 1035940076964331578) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967054545) (lf 1022435873809694758) (lf 14967054545) (lf 14967054545)) (node (lf 9445881521099734106302) (lf 1153042460952985622) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338427555) (lf 1144034161180262490) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1144046260438679664) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 1022438075651555408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 936853186835775520) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 7674728328156437577760) (lf 90119)) (node (lf 1035923583015338118) (lf 125353252028516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 1026938369496236116) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 1022439175700070488) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 3457387) (lf 1153035865627951152) (lf 1384601)) (node (lf 97318524510375) (lf 981880384332185646) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712273) (lf 1135032458745413732) (lf 1712273) (lf 1712273)) (node (lf 17114734831) (lf 8117288046444081840142) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 112162266718260) (lf 1153040265016705092) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1035926878395613236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1044959918052671508) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 1153040261795479572) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684894349) (lf 119860458725466) (lf 12684894349) (lf 12684894349)) (node (lf 16980091061) (lf 981886979388637242) (lf 16980091061) (lf 16980091061)) (node (lf 17248805025) (lf 846773493613166640) (lf 17248805025) (lf 17248805025)) (node (lf 17249067261) (lf 855771900465643546) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1204359) (lf 3547567) (lf 1153049058693939232) (lf 1204359)) (node (lf 11879653541) (lf 1135039055815114759) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1144039658134208596) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1153002877862707212) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3473785) (lf 990896383974932536) (lf 1155085)) (node (lf 8781505959233624260750) (lf 981883680853508148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022401787203895308) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 1153022669206519822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963853893275631750) (lf 1144013270325116980) (lf 1153049062854688862) (lf 963853893275631750)) (node (lf 11437512781245968597014) (lf 119860458373174) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357895706) (lf 140752723296278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783975) (lf 855771900197208086) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214780943) (lf 139651667968007) (lf 2214780943) (lf 2214780943)) (node (lf 175925618933792) (lf 9371927876426256826426) (lf 175925618933792) (lf 175925618933792)) (node (lf 1153042465383121056) (lf 124807321944120) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3260681) (lf 8117396139432208695322) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3391829) (lf 1153024869840420902) (lf 1351813)) (node (lf 11745452195) (lf 963865983540707374) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1026938370838528086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 936853185493598220) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3473791) (lf 8117540271112959230008) (lf 3288473615)) (node (lf 3691421747) (lf 112162266316852) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1022399588314824718) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958515) (lf 6789077440436839301140) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 8053506053) (lf 12416393367) (lf 12416393367)) (node (lf 12416614552) (lf 1026938369496236086) (lf 12416614552) (lf 12416614552)) (node (lf 16980353243) (lf 1022418281220735008) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 8117360108436166410262) (lf 2056411) (lf 2056411))) (node (node (lf 3422855203) (lf 9060679764) (lf 3422855203) (lf 3422855203)) (node (lf 11953940565910847266820) (lf 13691191380) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 134705812644037) (lf 1022435875286089788) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326229) (lf 6936714450018637217824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3473755) (lf 7674692308155511570480) (lf 598033)) (node (lf 12684927117) (lf 1135019267961356334) (lf 12684927117) (lf 12684927117)) (node (lf 1071978771065159878) (lf 8855473103149164445786) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177933) (lf 8191029986742780477454) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 981880385204600878) (lf 1153035866433257532) (lf 11879587985)) (node (lf 31339638579237) (lf 1144013269855010868) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653084887) (lf 140752723230734) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 7674638249566820237332) (lf 2056403) (lf 2056403))) (node (node (lf 14698111115) (lf 981886982274367546) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1144040757645852726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1022425978070679588) (lf 1827031) (lf 1827031)) (node (lf 1720444884832141406) (lf 7969876227838769135638) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 15369314469) (lf 1135024762768031830) (lf 15369314469) (lf 15369314469)) (node (lf 14430036163) (lf 1035953272311824484) (lf 14430036163) (lf 14430036163)) (node (lf 135805324288199) (lf 1022435875822960708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326247) (lf 7231952427191074488352) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 1153030366995988512) (lf 155659)) (node (lf 3825541159) (lf 1135032459483644004) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1135024762163740756) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642281) (lf 1022439175968505948) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3441009) (lf 1153043562209460272) (lf 1138699)) (node (lf 97318524477583) (lf 9298185929530488422446) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 9298240003512342544486) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958119) (lf 1153011674090078222) (lf 1958119) (lf 1958119))) (node (node (lf 10182981044251920580612) (lf 98961684070407) (lf 8191345269503022563398) (lf 10182981044251920580612)) (node (lf 9002857885867424759972) (lf 9372026952319524274228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 1022407285433204758) (lf 66526426865737) (lf 66526426865737)) (node (lf 138554908639412) (lf 6493947550754970746902) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14832279693) (lf 126457528508518) (lf 14832279693) (lf 14832279693)) (node (lf 12819316910) (lf 1135009369000935482) (lf 12819316910) (lf 12819316910)) (node (lf 17248788689) (lf 1022424879364341808) (lf 17248788689) (lf 17248788689)) (node (lf 3162371) (lf 8560009910810986151962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1153022670682914852) (lf 1335435)) (node (lf 15637815465) (lf 1144046255808168048) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1144040757645852756) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 1155211) (lf 3219847) (lf 7969876246530466807864) (lf 1155211)) (node (lf 7583703087) (lf 98964100005940) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076883) (lf 1022413881831981068) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303419314385) (lf 1153029266276384782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 13691297846) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 13691191350) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350219) (lf 1022420479841370138) (lf 122610379350219) (lf 122610379350219)) (node (lf 66527500640313) (lf 7969714098252183502870) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563287) (lf 119852807913477) (lf 6375563287) (lf 6375563287)) (node (lf 13624713411) (lf 9371972912422530613306) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1022435875017654328) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 936853186433122330) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3424599) (lf 6936804530807277813808) (lf 188423)) (node (lf 11879669925) (lf 1135002771930923054) (lf 11879669925) (lf 11879669925)) (node (lf 14027415695) (lf 9298194958719975735382) (lf 14027415695) (lf 14027415695)) (node (lf 1859787) (lf 5903624714399380570126) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 810743599364210734) (lf 8191345261806441168952) (lf 5435957261)) (node (lf 3691405347) (lf 1035940076561678388) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587159) (lf 1022408384407977998) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 6051252713483388846100) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 138547391594550) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1026940568519524406) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1022425977802244128) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 855785094336938006) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476967587) (lf 138547525812308) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1026938376475672662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 140750105632828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 6789194540624220913696) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 8560136023695180660784) (lf 79791760605869320014184452)) (node (lf 846773498378748044) (lf 1026916379263664174) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071978771065127054) (lf 1080983765390327898) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941733) (lf 6789095451536813932558) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 95666438078510) (lf 1153049060572987452) (lf 1543675923)) (node (lf 31339638464533) (lf 9298122882434240004148) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1022407285298987028) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 855785094202720276) (lf 1728691) (lf 1728691))) (node (node (lf 10805797005) (lf 1080966174210916410) (lf 10805797005) (lf 10805797005)) (node (lf 4094124085) (lf 138546787582006) (lf 4094124085) (lf 4094124085)) (node (lf 140202699612375) (lf 140752723410980) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358953183) (lf 8191291199919214952470) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 56628540153895) (lf 1026940570868416602) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1144039663368912996) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 140752723673156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195187) (lf 8191183119025716002848) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 548883) (lf 3277117) (lf 1153035864554209312) (lf 548883)) (node (lf 7046766629) (lf 126452763656294) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1080983764853276756) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 1044959923018727518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3391859) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 131403519221903) (lf 9372026949020989390894) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 9372081023002843512934) (lf 5839167571) (lf 5839167571)) (node (lf 1958063) (lf 855780695753490446) (lf 1958063) (lf 1958063))) (node (node (lf 12147925139) (lf 1035926879268028468) (lf 1153042464845299792) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 112162668757046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900403601495359512) (lf 124807321665558) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 7305604289999667413014) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889287708812) (lf 13691297912) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17047216302) (lf 8855401027962940342330) (lf 17047216302) (lf 17047216302)) (node (lf 14564335777) (lf 1022438073504071728) (lf 14564335777) (lf 14564335777)) (node (lf 3293443) (lf 855780696558796826) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3227975) (lf 6936768496512700645414) (lf 1597603)) (node (lf 3959808043) (lf 139647037456504) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 138546787582036) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 8560009903114404757516) (lf 811083) (lf 811083))) (node (node (lf 1679501) (lf 3441021) (lf 1153029269094957112) (lf 1679501)) (node (lf 11879702673) (lf 837768492375031860) (lf 11879702673) (lf 11879702673)) (node (lf 51132995624981) (lf 1022425976460066828) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445818464107210014928) (lf 8560262105793049591822) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214797333) (lf 117656670355510) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136281) (lf 119852807913526) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 1022435873004388378) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543862660726840) (lf 1153009475603660822) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1288081172622131214) (lf 125353251864660) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 14161633475) (lf 1135009369001230394) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1044936275599843384) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 1153035864151556122) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3211609) (lf 7969822198936891752496) (lf 1237127)) (node (lf 11476967565) (lf 8412553062806469427246) (lf 11476967565) (lf 11476967565)) (node (lf 14966988943) (lf 1135024762164019286) (lf 14966988943) (lf 14966988943)) (node (lf 1663147) (lf 5903633721598635327502) (lf 1663147) (lf 1663147))) (node (node (lf 82209907429036952849072140) (lf 837765197128482862) (lf 1153049060304551992) (lf 82209907429036952849072140)) (node (lf 92484965266054652776169490) (lf 1144026467618766900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232641372183) (lf 124807321600014) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 7674566191972782178324) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 139646903238710) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104750433446281242) (lf 1135026961187029046) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1826911) (lf 1022439171941974048) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 8560117995003019984918) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8338730055520019054755) (lf 139647037456468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1135024767532761174) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 124807858864198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3457381) (lf 999903582692818992) (lf 1646727)) (node (lf 1062952877562298508) (lf 1144009971320127534) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 184723389874192) (lf 1144034160576233562) (lf 184723389874192) (lf 184723389874192)) (node (lf 1957999) (lf 1153006176531857422) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1144009971790233646) (lf 999920076306759772) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 981883682867068980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1022420479438716948) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 8117396136133673811988) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684845205) (lf 1144016568860000314) (lf 12684845205) (lf 12684845205)) (node (lf 1423205656064114740) (lf 963882482926272570) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14967087313) (lf 124807321796646) (lf 14967087313) (lf 14967087313)) (node (lf 141304358756543) (lf 1153040261929697302) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88859811120682653817520134) (lf 119855828107354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1144040762880540774) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 1022439174492110918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 8191201133424225517600) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8560280130087163756576) (lf 1204357)) (node (lf 11342766245) (lf 1144040758250029158) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 1035953265466703956) (lf 6107521035) (lf 6107521035)) (node (lf 1049465172316979368) (lf 7674485122781442850828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 3375481) (lf 8560136028093227171896) (lf 13624270987)) (node (lf 105015105872015) (lf 837768490630168628) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 1144052852273938552) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 855785093800067086) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3691175955) (lf 98964972961844) (lf 1153042465382170712) (lf 3691175955)) (node (lf 65424767508519) (lf 1135009369000722486) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374549144) (lf 1022435872735952918) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800631) (lf 1153006177068728342) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282853150860) (lf 138552156323847) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 3825606689) (lf 8412697184591615311930) (lf 3825606689) (lf 3825606689)) (node (lf 999920078052524192) (lf 140754334122032) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3383707) (lf 1153018271965249562) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3211601) (lf 855785095410679846) (lf 303109)) (node (lf 1433771) (lf 810743598491795502) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898132676) (lf 981902374564741206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 1153018271025725452) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 3359103) (lf 1153030368606601272) (lf 783705509597364358)) (node (lf 16174686377) (lf 8486340042399976734772) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 1022439170599796748) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464106941382832) (lf 8560289127390813863950) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5972959257) (lf 125353251864630) (lf 5972959257) (lf 5972959257)) (node (lf 8120639529) (lf 8053751862) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1022407286104293408) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 6936768487716607623190) (lf 1007707) (lf 1007707))) (node (node (lf 270353) (lf 131950321729620) (lf 270353) (lf 270353)) (node (lf 55531042054213) (lf 119860458373204) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 140749837393976) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195157) (lf 8560289133987883630618) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3342681) (lf 1153022671488221232) (lf 204807)) (node (lf 15906250917) (lf 981896880630480942) (lf 15906250917) (lf 15906250917)) (node (lf 14966939791) (lf 8855464095949909688410) (lf 14966939791) (lf 14966939791)) (node (lf 8389533805) (lf 7305586271203111387150) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 112161864081454) (lf 140750240579644) (lf 14026940559)) (node (lf 12550824099) (lf 1035926877187506228) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1022435872199081998) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 6789194534027151147028) (lf 2023651) (lf 2023651))) (node (node (lf 6107389979) (lf 112162669387834) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559963) (lf 1135032458745249846) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604055) (lf 1022413883442593828) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 882809990636142614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 1035945571099918422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1080983771027472474) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 127558584090728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3457383) (lf 8560172052492199690288) (lf 1646725)) (node (lf 26941189316623) (lf 9298122879135705120814) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712333) (lf 9371981942711529554020) (lf 1712333) (lf 1712333)) (node (lf 8523735143) (lf 7231844330904412749838) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 98959670804487) (lf 7674737355146901635140) (lf 12013723795)) (node (lf 103915996995749) (lf 8855464075059188760628) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1022431474555158548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 1153024868632461332) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832607387) (lf 13691314260) (lf 14832607387) (lf 14832607387)) (node (lf 1548475) (lf 1080976073238118458) (lf 1548475) (lf 1548475)) (node (lf 17248805081) (lf 1022438072832983078) (lf 17248805081) (lf 17248805081)) (node (lf 9445881521099733975230) (lf 8560289131788860375062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 783718705347707014) (lf 1035953267547095140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 138552156323960) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 1022439175163199568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 972881983854805024) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 8191237162221244547104) (lf 155655)) (node (lf 1384489) (lf 125352379449351) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1035945568885194836) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 1044959922616074328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646745) (lf 3285391) (lf 1153040263674527792) (lf 1646745)) (node (lf 105015240155307) (lf 9298140893534214635566) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 1144039658134372452) (lf 14027432137) (lf 14027432137)) (node (lf 1974511) (lf 8191075022739054264334) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 112162266734644) (lf 1153042464039993412) (lf 1220629)) (node (lf 134702591025301) (lf 9298194940028278063156) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 140752723279892) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 1153042460818767892) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832377997) (lf 119860458741850) (lf 14832377997) (lf 14832377997)) (node (lf 16980091061) (lf 1026922976333430842) (lf 16980091061) (lf 16980091061)) (node (lf 14832836817) (lf 1022420481317765168) (lf 14832836817) (lf 14832836817)) (node (lf 17249067249) (lf 7305631313796454940698) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1335431) (lf 3178821) (lf 6789149506826970382372) (lf 1335431)) (node (lf 12416524453) (lf 1135039056553410672) (lf 12416524453) (lf 12416524453)) (node (lf 1663171) (lf 1080990361923141716) (lf 1663171) (lf 1663171)) (node (lf 1007725) (lf 5903633720499123699724) (lf 1007725) (lf 1007725))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 999903583229689912) (lf 1206973497100812292)) (node (lf 1450033) (lf 1026919677798301748) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1022405085738827788) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 8191201123528620867598) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117657945956486) (lf 1144013270459334708) (lf 117657945956486) (lf 117657945956486)) (node (lf 11437512780695877238806) (lf 125358016593974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 1022405086678351898) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 7231844335302459260950) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612439) (lf 139651668041854) (lf 6375612439) (lf 6375612439)) (node (lf 1597507) (lf 8486529196882861523002) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 104465953677368) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 8191183115727181119514) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3424597) (lf 999903582021730342) (lf 1613957)) (node (lf 12550791339) (lf 981880382318624814) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 9298185951520720978006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958115) (lf 8191291194421656813580) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3506559) (lf 8191327247407931654200) (lf 5435957263)) (node (lf 3959857203) (lf 963882482523619380) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1022401787338113038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7969669061156398088212) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 8926462006) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 117655797940278) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810651) (lf 1022420480244023328) (lf 1810651) (lf 1810651)) (node (lf 2056379) (lf 8191147084731138834454) (lf 2056379) (lf 2056379))) (node (node (lf 2886000675) (lf 138546787287045) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 138552156323924) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644005) (lf 1022438074309378108) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 6494001599448057430048) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3490139) (lf 7969840213335401267248) (lf 335897)) (node (lf 15906349221) (lf 1144026467216113710) (lf 15906349221) (lf 15906349221)) (node (lf 999913480043151502) (lf 1035947769116541018) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974509) (lf 8559964868217642598414) (lf 1974509) (lf 1974509))) (node (node (lf 14027071633) (lf 1026916381478387758) (lf 1153040264479834172) (lf 14027071633)) (node (lf 29140480991253) (lf 8043744285419708792884) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881943) (lf 140754333843470) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 8560081965106489327636) (lf 2056371) (lf 2056371))) (node (node (lf 14698373275) (lf 1026922978548154426) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 131949449314358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 1022435873675477028) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832075870) (lf 8191237156723686408214) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 15369412773) (lf 1135024762902249558) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 1080989268585611364) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 1022438074846249028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457327) (lf 7674674284960909033504) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8117504229121800667168) (lf 286731)) (node (lf 7046766631) (lf 1144039658604183652) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1144031961552699476) (lf 15638012101) (lf 15638012101)) (node (lf 108807751456828358694338600) (lf 1044959922884509788) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3457393) (lf 1153049059767681072) (lf 1006739467)) (node (lf 131403519221927) (lf 9371972905825460846638) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 9372026979807314968678) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 1153012773601722382) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 98965106884660) (lf 1153042464174211142) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1135006070466347060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 1022413882503069718) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023543) (lf 6789095455934860443670) (lf 2023543) (lf 2023543))) (node (node (lf 14832607381) (lf 131955086458885) (lf 14832607381) (lf 14832607381)) (node (lf 139650796044462) (lf 1144016568389894202) (lf 139650796044462) (lf 139650796044462)) (node (lf 14832771233) (lf 1022425978875985968) (lf 14832771233) (lf 14832771233)) (node (lf 3195139) (lf 1153009475872096282) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1153024869706203172) (lf 1597579)) (node (lf 15637881001) (lf 138547391594616) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 131949449314388) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 6789122472035066576908) (lf 1007727) (lf 1007727))) (node (node (lf 13758472331) (lf 3375485) (lf 8117450199120411656248) (lf 13758472331)) (node (lf 7583703057) (lf 1135006070465806388) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 828739303894351884) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419314353) (lf 1153030365788028942) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797335) (lf 13691314230) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 138552156323894) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 124807321698330) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164312) (lf 8117288050842128351254) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375563279) (lf 119855693643860) (lf 6375563279) (lf 6375563279)) (node (lf 14161584323) (lf 9298194943326812946490) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 990893079735795768) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 999903581216423962) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3490135) (lf 855785096081768496) (lf 319495)) (node (lf 12685025451) (lf 918836590242381870) (lf 12685025451) (lf 12685025451)) (node (lf 14966988999) (lf 1080981566367072342) (lf 14966988999) (lf 14966988999)) (node (lf 1859755) (lf 6789068429939049660430) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 810743599498428462) (lf 8560280143281303289912) (lf 3288604689)) (node (lf 3691405331) (lf 1080976072835465268) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721031) (lf 1022413881966198798) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 138546787041287) (lf 12416458905) (lf 12416458905)) (node (lf 33539064487963) (lf 1035947767908483126) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810637) (lf 1022431475360464928) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 7305739397988488773654) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013838499) (lf 139646433132549) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1035945575730430038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 140752723607612) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359007) (lf 6936768493214165762080) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1153024870511509552) (lf 1187975)) (node (lf 1062952877965000868) (lf 1035923578652622894) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1071978770662473870) (lf 9298239996915272777818) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980484301) (lf 7305604285601620901902) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 95666572296238) (lf 891820491110137924) (lf 1812111379)) (node (lf 64325255864341) (lf 8412697181293080428596) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609976631447) (lf 1022408384810631188) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 7231952420594004721684) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684894363) (lf 102263507845178) (lf 12684894363) (lf 12684894363)) (node (lf 8389107771) (lf 139646433427510) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 1022413883576811558) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953151) (lf 1153035863883120662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 56628540203047) (lf 1080983766262743130) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1080990368097239142) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1022431477910601798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277107) (lf 8560118000500578123808) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548899) (lf 3309885) (lf 8191327234213792120864) (lf 548899)) (node (lf 3825606697) (lf 126452897874022) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 119854821228628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 140752387334238) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3424627) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 105015105904807) (lf 1135002771931463726) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107603027) (lf 1135039055815180400) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 8191147080333092323342) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 1035926879402246196) (lf 1153043564356943952) (lf 12147957909)) (node (lf 31339772796967) (lf 102260219002934) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900403601361141784) (lf 1022424877619511318) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8121147447) (lf 7674539171474529533974) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853200020) (lf 13691314296) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094107697) (lf 963872582892437562) (lf 4094107697) (lf 4094107697)) (node (lf 17248755873) (lf 1022439173015715888) (lf 17248755873) (lf 17248755873)) (node (lf 3416479) (lf 8117360110635189665818) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 1144052852743716988) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323589) (lf 139646433427540) (lf 130306155323589) (lf 130306155323589)) (node (lf 811051) (lf 1153009474932572172) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3473789) (lf 7969885253729721565240) (lf 1171471)) (node (lf 16174686383) (lf 7896044232040197341236) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 1022431474018287628) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014896) (lf 1153040261392826382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410069) (lf 117656804573238) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 125351037141046) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029609626) (lf 1022438072027676698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496542763149099064) (lf 7305658333195195957270) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288081172219478030) (lf 125351037140999) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 8338874188302428700867) (lf 1144016568390189114) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1044959920468590648) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 8191327230915257237530) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3227993) (lf 8117396151526836600880) (lf 1368199)) (node (lf 12684976269) (lf 9371783754641110941742) (lf 12684976269) (lf 12684976269)) (node (lf 16040730767) (lf 1144031961552978006) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023323630321834) (lf 6493929531958414721038) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 837765197262700590) (lf 936853188714823740) (lf 9731956877)) (node (lf 12550840499) (lf 963869282075836468) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1022424877082640398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 8191075026037589147668) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 139646432886791) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446215706) (lf 1144034160575987766) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 69825364451415) (lf 1044959918857977888) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131196) (lf 1153022669743390742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 1144031966787518550) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 124808529952848) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7969786161343779700768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3359079) (lf 1044939578966605872) (lf 1187973)) (node (lf 1062952877964951692) (lf 8043744282121173909550) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 184725470322704) (lf 9372081016405773746266) (lf 184725470322704) (lf 184725470322704)) (node (lf 7584211047) (lf 6493974567954688507918) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 1144009971924451374) (lf 140752253861980) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 9298140896832749518900) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804116066455) (lf 124807321649172) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 8191183112428646236180) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832328853) (lf 13690896389) (lf 14832328853) (lf 14832328853)) (node (lf 12685107381) (lf 981896881435787322) (lf 12685107381) (lf 12685107381)) (node (lf 17248805085) (lf 1022424878693253158) (lf 17248805085) (lf 17248805085)) (node (lf 140204310257855) (lf 8191345243114743496726) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811120685952419553286) (lf 1135026961925505114) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 131955086524528) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1044959921408114758) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 8560136014899087638560) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1153042461624074272) (lf 1335429)) (node (lf 11879653543) (lf 131950321795184) (lf 11879653543) (lf 11879653543)) (node (lf 1679563) (lf 1080989262411497556) (lf 1679563) (lf 1679563)) (node (lf 1080992019110232232) (lf 1152999579327774732) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476885643) (lf 3408249) (lf 1153024871048380472) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 112162266071092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 1022395190134030348) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 8117396132835138928654) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5838921751) (lf 98964099989511) (lf 1153043564893814872) (lf 5838921751)) (node (lf 65424767508503) (lf 1144016568389681206) (lf 65424767508503) (lf 65424767508503)) (node (lf 52233044189211) (lf 1022438071759241238) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798679) (lf 6493974572352735019030) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 138552156414076) (lf 2214813719) (lf 2214813719)) (node (lf 175925887434800) (lf 8855419042361449857082) (lf 175925887434800) (lf 175925887434800)) (node (lf 1153043565163249824) (lf 846777891659677752) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3178761) (lf 6936804518712649908250) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3244369) (lf 7231952430489609371686) (lf 565253)) (node (lf 1400995) (lf 9371756733043346669614) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 9298140915524447191126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 8117396131735627300876) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3383707) (lf 7969930289725995352120) (lf 1187857)) (node (lf 16174686353) (lf 8855274923874838855732) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610133) (lf 1044959917515800588) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445818463007429755056) (lf 1153043559927758862) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5973155865) (lf 126452897726518) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 138546787287094) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718605909) (lf 1022408385615937568) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007675) (lf 855780696290361366) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 131950455947348) (lf 1319065) (lf 1319065)) (node (lf 11953868501719538221060) (lf 125358016594004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 107598678076771388835266596) (lf 124807321976892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 1153043560733065242) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598023) (lf 3359067) (lf 855787295105056816) (lf 598023)) (node (lf 12685025421) (lf 1026932876904267822) (lf 12685025421) (lf 12685025421)) (node (lf 14966907023) (lf 1026940569861783642) (lf 14966907023) (lf 14966907023)) (node (lf 8389501029) (lf 7674521152677973508110) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 95666437783598) (lf 8191237177614407335996) (lf 10805715085)) (node (lf 12550824083) (lf 1080962874132299828) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1022438071222370318) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 6936768486617095995412) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 102263507550266) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 1144039658134208566) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070935) (lf 1022418281489170468) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 999903580947988502) (lf 2089087) (lf 2089087))) (node (node (lf 12148056227) (lf 1080981567373705302) (lf 12148056227) (lf 12148056227)) (node (lf 12027736550504451858438) (lf 119860458618970) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214755541699262988326) (lf 17181728958) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211559) (lf 1153018272367902752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253521) (lf 3539303) (lf 1153029268558086192) (lf 1253521)) (node (lf 11142328842871013457958) (lf 8412697177994545545262) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16174948557) (lf 1080989262948466788) (lf 16174948557) (lf 16174948557)) (node (lf 7449927727) (lf 7305631307199385174030) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 98965106638900) (lf 1153030369411907652) (lf 14161207443)) (node (lf 103916265447589) (lf 1026919679140855860) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022435872601735188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 936853186030469140) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805747853) (lf 117661435084805) (lf 10805747853) (lf 10805747853)) (node (lf 16980091067) (lf 112162669264954) (lf 16980091067) (lf 16980091067)) (node (lf 14967054497) (lf 1044959919260631078) (lf 14967054497) (lf 14967054497)) (node (lf 9445881521099197104318) (lf 1153043560464629782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486285992611741450374) (lf 1035953267681312868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 139651667968120) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 1044959922079203408) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473719) (lf 990896382364319776) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 8560172043696106668064) (lf 286727)) (node (lf 2751782949) (lf 125353386246244) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1080981565829988436) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 140751984681048) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646761) (lf 3375473) (lf 8191345257408394657840) (lf 1646761)) (node (lf 97318524510351) (lf 9371927869829187059758) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948557) (lf 9372081021903331885156) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 8560009904213916385294) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801155093) (lf 98961684070405) (lf 1153049061109858372) (lf 46732801155093)) (node (lf 134702322458773) (lf 9371981916323250487348) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 1022401787874983958) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549813) (lf 1153049057888632852) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832607393) (lf 125358016864356) (lf 14832607393) (lf 14832607393)) (node (lf 2072765) (lf 1080966172667183162) (lf 2072765) (lf 2072765)) (node (lf 17248788697) (lf 846773495223779376) (lf 17248788697) (lf 17248788697)) (node (lf 17249050865) (lf 7674566195271317061658) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3195205) (lf 6936768495413189017636) (lf 1597575)) (node (lf 15637749925) (lf 1144046255673950320) (lf 15637749925) (lf 15637749925)) (node (lf 1794251) (lf 126451891093588) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 6493929530858903093260) (lf 893003) (lf 893003))) (node (node (lf 147335430619140) (lf 3539321) (lf 1044939579503476792) (lf 147335430619140)) (node (lf 3288719401) (lf 1035926877187260468) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 1022407284762116108) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 1153024868229808142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117657878806662) (lf 102263507337270) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 126457528238134) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 792718203456716826) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 7305631311597431685142) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612431) (lf 117656670355540) (lf 6375612431) (lf 6375612431)) (node (lf 4765294659) (lf 1026922977675739194) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 1022424879901212728) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 1153022670011826202) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1153042462026727462) (lf 1105927)) (node (lf 12550758563) (lf 1035923578652377134) (lf 12550758563) (lf 12550758563)) (node (lf 14027415751) (lf 9371972927815693402198) (lf 14027415751) (lf 14027415751)) (node (lf 1958091) (lf 1153035863212032012) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 3539327) (lf 8560262128882793775160) (lf 2214731789)) (node (lf 3557187619) (lf 981896881033134132) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1153003977911222292) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 9060679734) (lf 10805780629) (lf 10805780629)) (node (lf 12416516248) (lf 1135024762163740726) (lf 12416516248) (lf 12416516248)) (node (lf 14832853197) (lf 124807321747488) (lf 14832853197) (lf 14832853197)) (node (lf 2072701) (lf 1153018271696814102) (lf 2072701) (lf 2072701))) (node (node (lf 3422871587) (lf 138547391594580) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 139651667968084) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1022439173821022268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 6789149504627947126816) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3539291) (lf 8117414165925346115632) (lf 598041)) (node (lf 15906152589) (lf 963865983540953134) (lf 15906152589) (lf 15906152589)) (node (lf 1071971074081079438) (lf 9298194960918998990938) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16980484325) (lf 1153003977508569102) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 1080959577006932014) (lf 1153042463503122492) (lf 14027202705)) (node (lf 33538930286629) (lf 8412679166894570913844) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 1022399588717477908) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 1153018271562596372) (lf 1859795) (lf 1859795))) (node (node (lf 981886983751221386) (lf 1026922978682372154) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 1135039055815114806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089183) (lf 1022438072698765348) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 1153029266813255702) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526037914533249156) (lf 1144031962157006934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 125358016757860) (lf 15503909063) (lf 15503909063)) (node (lf 128108608413863) (lf 1022439174357893188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 7969822190140798730272) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 8191291205416773091360) (lf 548875)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1026940568519524436) (lf 14564335817) (lf 14564335817)) (node (lf 108807751488355205353373736) (lf 140752253116508) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812045835) (lf 3482023) (lf 855787295641927736) (lf 1812045835)) (node (lf 105015240155279) (lf 1035923579860729902) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 1135033558257041510) (lf 16174948497) (lf 16174948497)) (node (lf 2089199) (lf 6789194530728616263694) (lf 2089199) (lf 2089199))) (node (node (lf 10182981059645083369476) (lf 963869285364187188) (lf 1153049061244076102) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 1144013269855305780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 1022418280549646358) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523817079) (lf 6936669408524805292054) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832607373) (lf 131955086631024) (lf 14832607373) (lf 14832607373)) (node (lf 17047216314) (lf 8043744288718243676218) (lf 17047216314) (lf 17047216314)) (node (lf 17248788641) (lf 1022431476434206768) (lf 17248788641) (lf 17248788641)) (node (lf 3227907) (lf 6789194537325686030362) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1153042461892509732) (lf 1335443)) (node (lf 1400875) (lf 138547525812344) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1135039055815114836) (lf 114912724082885) (lf 114912724082885)) (node (lf 909387) (lf 7674566187574735667212) (lf 909387) (lf 909387))) (node (node (lf 1187981) (lf 3391869) (lf 8191237175415384080440) (lf 1187981)) (node (lf 11216124826914795094032) (lf 1144013269854765108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369429) (lf 1022418279878557708) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 1153035863346249742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 8926167094) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 139651667968054) (lf 8120639543) (lf 8120639543)) (node (lf 122610245001371) (lf 1022424877887946778) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466164280) (lf 8191075027137100775446) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375530511) (lf 119855827861588) (lf 6375530511) (lf 6375530511)) (node (lf 13624729795) (lf 9298239979323086733370) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1022438074040942648) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 8191246166121964421146) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3539287) (lf 7231952435987167510576) (lf 581639)) (node (lf 11879669901) (lf 837765193840148526) (lf 11879669901) (lf 11879669901)) (node (lf 16040730823) (lf 9298239994716249522262) (lf 16040730823) (lf 16040730823)) (node (lf 2056395) (lf 1153002877996924942) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 95666437537838) (lf 1153042463234687032) (lf 5436088337)) (node (lf 3959840803) (lf 112162266611764) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 1022418280012775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 6789122476433113088020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 138547525812278) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 1080983764853276726) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072797) (lf 1022435873407041568) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 7969822184643240591382) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11476983971) (lf 139646903238740) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1080981572004216918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8707908163813707907236) (lf 140754334220348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490079) (lf 855780696961450016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253511) (lf 3391845) (lf 972881984928546864) (lf 1253511)) (node (lf 1062946280492531852) (lf 95665565368366) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1712209) (lf 9372026973210245202010) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 7674539167076483022862) (lf 2072813) (lf 2072813))) (node (node (lf 1812127763) (lf 1135002772535476270) (lf 972885284402954308) (lf 1812127763)) (node (lf 33538661720085) (lf 8486484157588052852788) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1022413882368851988) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 7674674278363839266836) (lf 2007157) (lf 2007157))) (node (node (lf 14832378011) (lf 1135009369605242938) (lf 14832378011) (lf 14832378011)) (node (lf 68723570860085) (lf 1144052852273938486) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 1022418281623388198) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 8117540252421261557782) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88858040197222780681601030) (lf 1080983766396960858) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 126457528385638) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 1022435875957178438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 1153022670414479392) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1153040262600785952) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1135033558995271782) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1135026961187029076) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 140753059471464) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403045515) (lf 3539315) (lf 8117414170323392626744) (lf 10403045515)) (node (lf 96218744414351) (lf 1144009971320422446) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1144046255204139120) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 1153018271159943182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 1153049061915164752) (lf 810731505810817156)) (node (lf 31339772796951) (lf 981886979388424246) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 1022425977131155478) (lf 14564384969) (lf 14564384969)) (node (lf 8523800679) (lf 8191048005539336503318) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200012) (lf 138552156323845) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094107681) (lf 9298122885732774887482) (lf 4094107681) (lf 4094107681)) (node (lf 17248690337) (lf 1044959919931719728) (lf 17248690337) (lf 17248690337)) (node (lf 3514795) (lf 8191147086930162090010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3293511) (lf 1153018272770555942) (lf 106501)) (node (lf 3959775267) (lf 1144052852877934716) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1144052852273938516) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007659) (lf 6936768482219049484300) (lf 1007659) (lf 1007659))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 8117459206319666413624) (lf 9961448974183116652550)) (node (lf 132503030849705) (lf 8043618184630142189620) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076869) (lf 1022435872064864268) (lf 51133264076869) (lf 51133264076869)) (node (lf 8892402629997261095088) (lf 8191345238716696985614) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 119855693643830) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 126450682986550) (lf 8120639541) (lf 8120639541)) (node (lf 9224362949183415074970) (lf 1044959918455324698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 8191102048734865047574) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 125353386082388) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 140749837197368) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408145) (lf 1153040262198132762) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1630343) (lf 3277145) (lf 8191183127821809025072) (lf 1630343)) (node (lf 12685025445) (lf 112161863663662) (lf 12685025445) (lf 12685025445)) (node (lf 14966939847) (lf 9372081014206750490710) (lf 14966939847) (lf 14966939847)) (node (lf 1941613) (lf 6789077437138304417806) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 112161864065070) (lf 972881985733853244) (lf 10805715087)) (node (lf 12148170915) (lf 981883680853753908) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 1022425976594284558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8560009907512451268628) (lf 2007251) (lf 2007251))) (node (node (lf 6107127827) (lf 139647037456438) (lf 6107127827) (lf 6107127827)) (node (lf 94905178115550791936065562) (lf 1035953265466703926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087639) (lf 140752723378208) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345000124) (lf 8191201127926667378710) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132748219717271556) (lf 1026938369496236039) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027664485213765386246) (lf 1026940575498928218) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731273252903) (lf 124809066823768) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260709) (lf 8117360113933724549152) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3408231) (lf 140750240481328) (lf 1253509)) (node (lf 1433647) (lf 8855401021365870575662) (lf 1433647) (lf 1433647)) (node (lf 1513271052884049936) (lf 1035953266674679908) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8523751535) (lf 6789122473134578204686) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 98959670804485) (lf 1044957172092174430) (lf 14161191059)) (node (lf 101716973740197) (lf 9371927873127721943092) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1022424877485293588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 8560117993903508357140) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684845197) (lf 13691297876) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 1026932877709574202) (lf 12685107381) (lf 12685107381)) (node (lf 14967087265) (lf 1022425978204897318) (lf 14967087265) (lf 14967087265)) (node (lf 9445881521099734106334) (lf 8560280124589605617686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196643) (lf 1144034161046044762) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 1135039061183922288) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1022435876628267088) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 1153024869437767712) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 8560289137286418513952) (lf 1597573)) (node (lf 12416524455) (lf 131950456012912) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 125352379449428) (lf 13758980291) (lf 13758980291)) (node (lf 1080992018976014504) (lf 6493920523659648335884) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624369291) (lf 3424633) (lf 936853188446388280) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 98961684086836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 1022398488668962828) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488242360368) (lf 8191183109130111352846) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 1153043565162250332) (lf 84023517546404981246148614)) (node (lf 11437512781245968695334) (lf 13690896438) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104576584825608357357961290) (lf 1022439171270885398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798647) (lf 6789122477532624715798) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 139651667968005) (lf 2214813711) (lf 2214813711)) (node (lf 175925887434784) (lf 981886981401952314) (lf 175925887434784) (lf 175925887434784)) (node (lf 1153043565163184288) (lf 1022420481854636088) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3211529) (lf 855785094605373466) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3260753) (lf 8560118003799113007142) (lf 1155205)) (node (lf 1532075) (lf 112161863417902) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 9371927891819419615318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 8560117989505461846028) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3408255) (lf 8560226100085774745656) (lf 1140973581)) (node (lf 1080961229026295952) (lf 9297996781644673400884) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51132995510293) (lf 140752723214348) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 1153049057485979662) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 131950321729590) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 139646433132598) (lf 101716906541208) (lf 101716906541208)) (node (lf 191323345494100) (lf 1022413883174158368) (lf 191323345494100) (lf 191323345494100)) (node (lf 2072827) (lf 7231916392896497319958) (lf 2072827) (lf 2072827))) (node (node (lf 1319057) (lf 8926462036) (lf 1319057) (lf 1319057)) (node (lf 11953940559313576148996) (lf 126457528238164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132933) (lf 1022424880169648188) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 1153049058291286042) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3391835) (lf 7231970450385677025328) (lf 204817)) (node (lf 15906349233) (lf 1080976072432812078) (lf 15906349233) (lf 15906349233)) (node (lf 16040648847) (lf 9298185953719744233562) (lf 16040648847) (lf 16040648847)) (node (lf 16175177957) (lf 7969669057857863204878) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 95666572001326) (lf 1153029269363392572) (lf 11879456909)) (node (lf 837768498751226002) (lf 98964100251700) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748119) (lf 1022439170734014478) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 855780696156143636) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 963872583764852794) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 126451891093558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 1022420480512458788) (lf 1827035) (lf 1827035)) (node (lf 14093884496544902529118) (lf 1044939577221775382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15369281699) (lf 117656670634070) (lf 15369281699) (lf 15369281699)) (node (lf 14430052551) (lf 1135026966556016730) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 6936804522011184791584) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3309929) (lf 1153030368069730352) (lf 1384593)) (node (lf 11142328842871013457934) (lf 8486484154289517969454) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712329) (lf 9298240002412830916708) (lf 1712329) (lf 1712329)) (node (lf 8523735087) (lf 7674566188674247294990) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 837768495663366196) (lf 1153035866970128452) (lf 12013756563)) (node (lf 103916265447573) (lf 9371972909123995729972) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 1022438071625023508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 8191291198819703324692) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894357) (lf 117661435084807) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 1135019268766662714) (lf 16980091067) (lf 16980091067)) (node (lf 17248805073) (lf 140752723427366) (lf 17248805073) (lf 17248805073)) (node (lf 9408965512754617893054) (lf 1153049058022850582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035920284480454790) (lf 1080989263820882020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 1144052857508446332) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 140752723771472) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522871) (lf 999903581619077152) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p36338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35f2932d26500d549fe0359265015149f634284810d6549d611f9274a07b00fc02186b50c9209ba812c043008a409481f85b5207949ee34085eca4f3434c81585b5216549de8a68818a4eb0dec1394873911e21ca939c7410e8a0a3c1c852718cf617623d0c8990f4201aa923c477248e01aa925c06b2496075a937c6f90cba1694187830d03aa0da42dc874b24db21c445088b2a4d70a240fe47c591521f1292ac14d24a9224e45888930d9d1e8e3d1806aa4d3499c08588530f7722ac3dd526787ee1452932c7ab0f3d498e1f4846ca4c3123c044525f8642230492ec8a10ff5496e38092599142225644a86ce8fe322c43f8525790761eae45587aaa4ab038c044525381ca0222928c0af04e1493e1b8836d1571493603581d924971f4c3cf47a38f46042c44287bea49314548cbc06b232e215a923d2470f41215642a9247913220f2922c2bd01111f5644c87d4a48728345078088a25b44b41ce524182a20222150c2b50d0e0a8291fd1310df6189c3a4523d86aa203c293523b8e861a3c213877f0dba14c2913c7430a6a14cc3239226a473488429b8655094e12941209237847a00d2440c37b110148d616e82db084548ce39d82c902b6451c290880f901e208c43352318e821c8c3448778a45f1cf48945209a4121de2425c8a1109548b62ac87649177208c407487b8ffa2016447887a8ec322ec40287390ec21b241a8522b8e721c643b05229a29a22b2913c6dd0efd48961b6915aa3531cf48d4515b8e7a056c89783530c72456a911c7170cf61d7a910c64b0dce14da90fc4270ca948763498654a43717dc34d521984520d2290bc47d08cd485620e843aa427103404451d58e8a09241b2912505b60b748ea4617a32e01aa124c7450ca6091c1248616a423125c26b520f8e8a0e243be520d8bce186a905c6630d651b0633b86c0a4131b7c1af48838cee1d7a31dc8830c75481e3418776a40b150c3ab86d70a6122be0b288aea4071c943bb52018e6e1c643b151d38e8a1bac16d82dd23a614e28ffc7450a8a059429a85330ca61bac1b348af8e8a151421385348f2b1e5445751c7848a19523cdc7470f111b0639d86c10f36471a8f4d1e9109547f63a2824507121a441af86df0efd2176338885ca3f708fc1bd885d816609c23cdc85d0ebe1e6c35f88ad0e9147e645e885ca38f1cec29185210c5e471a8fbc6830ef947d61d088af1162206a8f9d1e70ca91b0639b88bb117e1e6c3ca88ad10be148c29086270d821d228f8c0f9024d13fe3388ace89f313fc36e84f8a3df19fc8f6c7390e361d828f5c6850ca947a645088c0a3cf10a42128034a3cb1ce43a491e3a362478639c87170cf61d822efc5a70bbd477e2d6868b07ce1c9c2f951dd883a46f28edc6fb15bd4766110821b0b99449e2d685b103f92196432912722b11e5e3cb8864a3af22c442f51d5885a474e21580348847108c20f8034a3a31bb41d9c09f0766040401a51cf86fa19bc13651cd8ce20dec8d551cb8bee176a8e4c8791181471e363875ea38b16bc2d880348ecb1ce43b251c38a9619b43ac51c18d3646fe45788b11111221e8958886a37b19c48bf51bb8cee46e639c8760a36f16ac38286670b9946d612282a0a36716ac335917ea363467c45d4879914221e28d7c23304f90d0e1a1863aa35b037c15f48638c76218c4478882a35702cc13951a985920d428d3c23305920d628d2c14502411d7e39c875ea34705441a451a190ba467e45e88ac8fcb223c3f2519d83f61a340ff519b81e2045a8ccc06b1006465e44287a2a32b01542f0828d03f90c4e021821b0392079a184c3090db20c4a8c9c055043a0a240fd5191893e14ca07ac0f701ea1bb28c7c2d506bd463636f86eb09ed462e26d84e30dd946268c48fcb04323f6a8c4c215042e3fb28c3c1010a5a12a28c2c041029202228b8c5e7080e45c28c1c30d06121c24113861aa303460480383f5202146061fe83f9200545fe3a2823f0ca945f620e86548003003c00084bb077945ee0078001097e0ef28b8c05522e145e602a821f011145de1c58691071d45d611d867122e7108432a517183fe00cc1f4516f80ae101c044516da0461a5c809516b9fb21dcc7ee51698b5a1d0439186eca2cf05a40b68310a2cb05f40c18310a2c71044355861c8fa722ac3e95161843601540e481fe905f22a4417515f890a02228aec737100a20343cd8797115a219429085230d82189c3a8515b8d9a14928acc7390e361d9a8abc411011145568a8875122a722b43cd880511220d4431a86cea2a3188c31486cf06a2453e44a88a11011450e3a1855f2285453645e8804a2971ce4164871b06b245043b0514986520e7a410c2d50621172e2d585ca8f331e64410514782b60d628a2c74f0c520d422b4c743093e15a48a1c4270a6144f63a1849f0ad2109c29c48078e7244f43cd88ad2272201c3ca88bf0ec61d9435f86210e9544e61a986c32271450645f913f9162201a89ec739100a22ec1a986c90ec544ee1628350a2730d54314874aa26f103430e51358e72217442f879b0f2a22b445f87490c421d7a440c23f06c50d0e458888086830d0c0418340a2671bdc19b8730a2631cec24a853d0a3d44be39d815b06a944b640c912b917a22ea894c71b0ec5449e3cb88c4a24b14dc37583648c2f14dc25284a70069185630a80870c2d) (ReplayFast.packedGroup 6 0x4bbe1128346a5db03e4975c14302414ba637985f90e5d4b9e16a92e5847e0d92971c22d0c394b861bb8364a5bf1e7c3f081eea5bb09141af52db83ca0c2a96cd1a10ea14b5e2a685a2a5ab0864105888c9143475c3ca88a0a5a7047c3e28790a5a31c142e552cf8a9e1d5a966c47b083a118a962c69124054ace348877ca4ff08ec32a5255884e4952938c4270a8614c2937c5410a6149ae34785670eed498e24f92558a8a14c291fc7250ade455291ec22b0c3148e607c8120a41313e427b84a3024148162ae849f0a6146ae1198358a30f08ac30e51558d1e1dda232c64708c945461d483e8a28f14143965145809e4b3289dc04f258944e601b927ea2531cdc93751258e8648e245ec73d247922c639b915491571cdc8a2409980a20262454c02124c5228639b923e8c4b18948a8489f8e6e44e244cc7432409225e3a0920891231d14892488f8e7a451a446c5a725651d9e39c8766910b1cf489d487f8b4e49c243ac05524d521c6114925490df19c48d5486d8e7244a2000c3f70001136e26d91868bbb169c2ee43558e7a0d522dbc5a50b6d042601c81088bb3169c2ec41d9807607620edc03b03b5075e01d81d6877f00f41df43bd807a0ef21e0c03d0781029e01b80a6814b00dc05240a9806e02a208fc04b023d043601c810c816f012405b41f1809a07c20f9c04d03e507be02681ee822300e408843c3807a0f0a0fac04d03e9043e01c810e821700e408543d9809e0f621edc04f07b50f5e02783d687bb013c1ee47638e721d8a2edc5a70bb5210e458884290d722c443747a7917a1e9a423c8bd10e920fe45e88468fef22f43fb47cd917a1f3200bc885002d20ae442882a8fbf22143ef47d7910a1f5a3d7c8850f5d20d6442883e9067221441a478f91321e3a414c89910511ef644c87bc9047226441947ff90461ffa3fac8230fe92136436884c8f9f21b43e7463b911e18ea434c88f1119216e450889e8fe722843f9484591422112416c8a110e1205e40b882c9083205c42d4839902e2102413c81710712056435887e8fdb21ac40a47e990d61fa23f0c86b0fc11f6643587d88f4b22ac3d2478d91561e323f5c8ab10d11f6e45588268f1722a43c547b791521f6a367c8970d9d1e9e44886ce85a71fb416947a58fd60b4a069c7b701a501ae3d3806a8f3f1e94035479d8f3e01aa3c8c79d00d5005e3c880168f271e4c00b478f8f1e005a3c6c78d002d16f60ea85bca39719d42d391ca90bf15640ad83530d9a1ce41aa86390d9218c43af88bf1162217c29343518e7a0d421acc73d06b10d4e39e835286af1cf41ab47498e6e1d223a8c7370ea11d3e39b874e8a471cec29145278e76149a28fc73b0a3d148639d85208a4b1cec29245b98b4a16e22ddc5a50b7516f62d285bca34b014c8d2527b8b5a49ea953c47d254d4a8e33192a2a3f719c48fd48818e8a2202150c23b054147de3a091f6a40f1d04903523b8ada48ea907c691241d480e3a09202a32b08748ca519d80aa46728ecc5ab23b1466e020919aa39f08fc8e751f180a647c28e1c73f238546463a19190a31f1d148c75171844245c28b1c22d22c507ee02a81fa83fb01540fe41ff80aa07fa101c05504050fa602b83e88ef71d043bd47798e821de23bec7410ef91dde3a087768eff1d043bf420180aa080229ac7430a6914ce3a1853286cf1d141b345398e8614e2298c7430a6114de3a185368eaf1cfc3ab41d38b62074a1dac5af076917ce2d685f28247014c091412780a6049a092c053024902ee02880ba822f010408b412180a604822e6c5ab0b9917462d585d08be316b42f845ef8b5a17ba2f6c5ad0bd917ae2d685ea83cf010c0f343cb808a0f2a1e4c04507910f3e02283ce879b01141e643d1808a0f421afc74506bd0d863a2836086c71d141b143658e8a0d922e7c5ab0b9d174e2d585d28eb71cfc3ad47598e7e1d623aac73f0ea91d4e39f8752a55f1cdc95752a580864a92944c665251148863a19220a24f0154893478b8f16005a966c0d125894b2e06680d11fc94b2608e832f1ea94b1e1cd9022a58b0fbc92340998176026404d8654a58701ac08487bb0f3d41260f685fb20914b0608e8f7ea57f2a541558c94a57b0fa42d783b10dd94aee376810301414ae625084a30069028632680a0a4d304dc01e92688143192c05091c4a56f40cc82583191e754ad67fb909d073641b2959c67b0bb54ac60288055053d4abe39d873d17414ab602b84f88ecf19f438b8766a55716942d38c78a4c700b42149262a55308fc1bd816b04e14a9e342841d08d14a96038802503cd4a8e34292a188fa1ae294fc5a70cfa1c7c0f685da8ec31cdc3b0529d8df219743a5c7370e954a6e11f826e8ff722843fd8320a53340b477d82eb21394a5e020804319e6357c1758d9ea52b1a14240846aa04b0ca4854487d85860ca42d2867d0e3e07b4812831f0bea1ffc2ed882310f940ee0f6903aa52708cc8d4474d8e6e1d3289dc23322754a460f482a504f94a3e34284810d71467e34086b48ec31d2c8cf8760a51b15543af528b91721e641ce51e38e6e478c3a55269897649a226ec4dd0dd949d616282f0a1df21ec94350ed807e010c93a4f5ba1de43b42688f5aa51300fc02182b5047609ba943c2c306520c7a942c6490d714a0e3f2880a912b22842488894a29f453c3675281840e)) (q (ReplayFast.packedGroup 6 0x526e4438698a93311ec1e4549785d6075aa4ac0fd01f61bb2a49c41d0d265182a48c0c5014a1eb441183d6a91f00bc9a7548d897603ac086548b8c7a191c21f4445888a190421e548985b6091c1b2545d87da0e9c085945d0779521e33585cca90b033ca41c83d08e552060a1821f06891f8e2eb81f107ba209c3f1517d879a0f24334917ca8ff00dc06587908b7f10342258655086b16fc21a83caa8fb178c27383e8a8f7031c01b804b01d61e8aa3cc6430ca61102a3bc14d01ae484a000c001014951d61808116a8e7197c30d54718b0e161435c546f8e12174a3e5c8270f9551b625d83a7077911ae08282eb09760c3c56c446588ca11aaa35c6890efd1fa63cf87e9055d4936026803b038249340f887b70fa21e4430181d8a8d30ef4a33c8170f65519604393e2a793020c9e453418a8e4d02a31c63d0c8e1102a30c67124fd517e0979138a8bb205c3e1545b90320e7a926c03b0bfa17dc92651c18cb64702a2cc3f30f41515e04382bea8ab196c37e83710e95514e08e93d91ee55146320865304d9513e337944d8e0e1d6aa25c13701d6134408f5449883a1102a23c671088551160138088a8870b641a2544181fe1bb2a1fc0eb021550f60e681e6a877089c01780f5060e50e62e281e68f83171c30f47b180ce018c03481d70fb21f043d8942ba8560422a1bd42903ad50d62f3861ca8674f3408554318b8e0f32a17c0ed021550b63dd810aa857002c05254298fb21f02a13c319038207ca3dac7ab0f695096335865504a61732a11d3cd0149508617581090f7e1ebc3eb80a5001a076a05bc08d016d507e2e183cc8d8b1b14365941da372506e8a08350a833088c0f351c1a3821d22a0bd1e727a95056161832905e1504e0e081db03e616cc2ea861aa427011490954118c2e01ac3e48827023e004c1eb540f8b8e0f42a06c41d2817153498f5409893e13ea421c8431139229642d872e909b21344525407892e124c60b54058de61c3c39788a3113621cc89585b7280718848dc54018f4e226a9ffc2c911614ff60a493fb85fe0d2223ac0cf018a39d2238c47100c611d29fcc29b07254fde0a483109af337bc6bc85d71c094fd625c810aa7e70364147927301314fc60a18346a7df4fbc587870318694fbe37a86f715c54fb638b91e1239221fa9f5c10300694fa62a6843aa7cf08cc13f53e5812602ea9f1c085068d45462009150a7c31c5c8f092e927bf216c46053dd8382075a9bec54526f90d8e11f8362a7b71b641b253d9828204929ebc1090f761f1a9eac68b0ca94f4e3218364a6fb4df49e8c54d17b54f3e122938ca6f3124c9bc53cd8f5e1efa9e5c2c506d60d4a9e4c07d057d4df62a7937ca78f09141b353c58e1e1d8a9c9c11d0e424f0244bc389112d4df69c9937ca63b1c6c98e515d82b64572140c1e90501495e065847924ae02929c9d3930a9a2fe49e291350ac61c645e753c58a9a2f029c9c75d27254f0e07c8122a7830ca41618320a77f08fc1bd835e916f231445b87650ec6188435f8748a2bb0db48ae53bd86da227a9ddc70f27114eb64338797117623149d653b98d924e8a9dbc1d50b714ed6345872707ce17aa9d9c4130c3d4ec61619258a75f18e41ac53ad8eca1d8c31886c906b14eae1b78884a7531bec3a653a78e0e1d529d2c71124b14e8e119888ea74318a41ab539f8c521d429cec23b04e14e6e06380a8a733056c1ab5397892a14829cac69107121dfa9c9c5670a9a2fe29c8c1e506214e3e1bb82d5266a4db29c6c377231d4db61bb936ca2930dc48a4538b865e1cc296dc70925b54e263a49387a3621d8a9c2c7270dd94e0e23d841d264b1a2c99253818c66147a9bfc09300694df62a68bf6a6f71c9c2f95379823a4dde28284d6a6eb1c8438a8c4ca46704fc090486582b648cc290863110c94dce0f285cca6e3472494f487b8e3e07b494f887b063d4dbe2d3871f24b14db616a8360a6d717d42f6536990b61cc29b3c7a71159484608e9210a6cb194c1385363892e12546035361823a1c84908535f85920d4a8aed15d06a54d760a28124a6b71fd43675359843e080244bc691048a225a8e8c7710eda47448bf53578c72149a9aac14d068d4d4e16a830ca6a31c943bf4f7186f64b92758cf7103463ac2132c2650ca94d3e0a08120a69b07949a5c66b0ba54d1e9a38b29083a11ec98f53498c4e1d229a3c54d16514d161bc875aa68705948ea534188424c7a99fc16526714cf642d8808a67708fc1af53398842151c29b533785aa1bb299ac365048a0e4a999c67124294cc61fe8219248d4cbe45f87950e914cb632e86f90e914cae11f918ea65313dc2c28462a64f07741365135892a44d2937c42124dd4c961f38462a6470eb41e453218e461a243bb531f8ce202cc220531d8f2e23143b153178e06496289ac6fb0a7a228489a851f117e4c5a8f4d1e909ad4c6e411883ca63344ac28f93178c5e1d7a987c5f507a617aa85dd0bb09a23d528ecc5eb0be218f434691d9261e07ea98ac5f52627140c3965311a3621d2a987c1c90b994c360f483d30be54c2e0ce84d6a6131d2c983d22906a54c163448723080a4c0e20985eaa60308840fd52ff877a205c03552fd8cce1c143a952fb86fe0e3a97cc09908cd4bde423889aa017405c80584d11e654bd6193830aa5a3199c96852f3812e02ea978c7951139) (q (ReplayFast.packedGroup 6 0x110a8abc0e722ad564601e83f70c2d563e383870503cd5626ac48dbcab1b1344690558bab1636141cd8d9eab170e5c1cc8d80ab130e5c6d15587812e4712ac1c64d2b0533ce6798d5d1b3e0bbc678558581823362ac1c2732ac609c2ac0cce9026e353aabfc66f0daa0e1cabec54f0eb555ee2fd8c1aaaf3103c23153f1844a4fc2abbc2e9026a042257ec5ad15fa2fd4abac5f717dd2bf630085f917d92bee2d585ad15f22bf42fd8afaaabb040c8e25559aab237a41fa8dfca50355749408d68aae7042400881d6aae30bbc9ee556f8d5a1852ab6c13b026633f2ab5c0d527c955a6021803f04e5559e0639565811e0292ab1c5ab0b625062ab0c0d101863362584cb091605557e1778ad899e7557c67982e719d5557e17482eb1abd4fde1a093f7068d5576109820d1ab1556e01e803b1ac155661fe83f91bc1555e0e0924aaaab4f7c8f05553818e033c65a55518f421e743d6954f8f7650aaa98d5311811553601c803d19ed552e06c9549851e0afaaa3c6450c96118aaa2c3011c05550e02680491995547634b951c9adb35b46cb82091af935b610b820d1ad9547e202951eaa8333e42688ce6aa7f02140438348a9371964a4d4cf599ea12ec6e8553d983e17dc613553b97862efc2fc8bbc961317dc58455398b5616b4116861b010a0d22701c5ab0b62380aa9bc5b51a9154d641587c8aa67013c0258d16aa6316ac2d68c050bf2300aa97c6db0dce13f422684faaa5b12fc56c552b9c2e38243958db8aa5318e429255278b5616c411381e6aa4b37ac25d8e08aa47352425d8d4eaa4316ac2d783ccaa3f16b42d784e107d1547613d87e8a1df1c7c94f81ed21dd546e15d822d0d69546618c8d08a9030104a4055179ad2340c1758db4aa2b16ac2d68c23186217dc61555139b6a0e6c6cb55119aa236bc1cd8d92aa1f05440448229044a09ba701c22503cd37ce6ab8db90736366268fcdf31c06134468f550d856a1ad2a40c0f3012a47129d0c8b5115a21a48a693a10d314dce1c3920d8e0a1d6a8cbc16302be00d2502c6770e1e46e248ec70926e51726203920c80b7012c02d8e6687c3465c28741d187e20e9c25d83db0a2220cc42b405d8cd6172a02dc1d1009e3ab448e84e91d6a0f845028e4f00b63aac1d495070e12170c2e48ebe80b72814727804f1d5a24742748eb5098e013474684bb00b6242c8b885b306263a2c17594811d45016e25d84c7000a016c02e82e12a170434a84c7c31082143a502c3e1009e3ab448e84e91d6a07440268e8d23360c1c18287091d163a8ca838eab140a3afc906c2212419281639585b51409541e1d483cc87c3013c756891d09d23ad427884c7009a3a341f08407080610048b08ebf1d563a2c2da9171097612dc7278eb9030216828b8c00900b6017428783c1138320ac42b491d809a3a340278ead22e23afca838eb5123a0214043840102463aac0788e4f0976270439583471d452476a838eb5009e3ab40268e8d22e23afc09381d1006203c472785c90e120f3475584bb138226d439585b51d460c0c74545c983a2013474694811d461cac4e0891d09760bac7558e8b0b920f32a83c04f1d5a051467141d1809e3ab40e88ea9828a33962748ce3880a146a4ebc5e903fd13be213846883a307447448141009a3a340278ead19ca338c27785e909eb525409044ef809a3a340278ead19ca338c9a78031005e03ec0ff84ef010e0fa2146c28d057d07460278ead19ca338c0e884ef13ae013c7568ce303a233940268e8d0bd2525409384ef89de13d437641d1809a3a34a8381d11d524fc47514ea987363a5c8c98ea8aa0f087410f8e9707363a8aa82c7bb0211275e75a804d1d1a013c75691511d5645848b88e8b0ba23afc2da89b513ae14145025503843e07fa8cdc13f233554060f38313044e17b2123c2db048e0d7a980c5f3260217aaa7fc669078e174aa7ec67104e552b637994aca9f7037c073843ea9f3035c97954f78842150429a51d38dd6474aa7ac15529e7125c293536990da0cbc9b488c0a943528444d54f18cba17e497a475f8cc20de49d346bda6221d7a35dc6bd0c7a1aeaa77c663090e1acaa76c141024553ae3a492f10e5953a61f393b529ba14042f991a5044200bc0fd524d842649327cecf9d03424262a73c3d308de118aa72c1430249211e42388aca9c722d44348698a3a714e421691d2a9c3127c27b54df8cd24852a6ec3e70e4e13da946c7192519536e3ca874aa3ab14b48ea54d98c021cb2a6bc36d261153560ad8f1aa9a70edc2db54d18aba4642a67c42708c553363c08754a997157493754c9a37218c41a854c78fe6216c92c82f3095e1cc2a62c72f2987216c4455275866e49d21a7c635069e224aa60c683240552fe9ef91b8a97b159c990535ba82a0b0c9ad54bb8ac21ddaa5cc40d07a152de16187a6a4ef49dc1ce54b5839207eaa4dc6770e1e1804a4d91b8a42b11ec90a52f591862304439885b0b721cbc0ea92f4a93b0a94a4e54b38dbe0c2aa51d4a3118552c60f2866b04d952be34d85b910d721ac44448a5914a2302a55c6010b7252ac39754ad8c0216daa55c86b11394ede43993b6a95344ac8dc54a785b2044c18654a584ea09c40ee82410069528e434869aa94344ac3af549f8dfa0dbc3a548db91ae236c9a18a5aa93b075413645bd876e16f29b9c66b26e5) (ReplayFast.packedGroup 6 0x523417081e70b660f0419588248bc713443dc832b905e0f5a07bc30301ee3b7420981d120be0cac08c8023003600bc05e808902a2053c95b8fcd03f60304b0a432b874e04ac0258119007201940178791105e0cac2f181ff068e4ada2f1c4130baa0f6c263851a865704640a892b703fe17541ec430387da074482f40f79dba04ac025803900ca03dc832841303a2417c1d3832b09a641a42f1806b102e0c0c2d983c1097e15c48334303805e0c0c0f345e38046006c05e8089029e3f3406780c120c60ce62298e9086570e9c07485e286070b6476e80f720ca074482f83a7082604ac0748d851b120c0c8c185d50c3e1994340832b09a641a42bc857b0d710cae08f87cb07b50c0e16c84130052008c00d802f2c460c0c30d92b927090746018943081ef00bc018962928961f1c3dd812b03a252342d982e103cd0196017820500d2541479d80f72096084410c902720d601942038413081a4184832905f06723b74b1882e10656079c2d981d0867303dc825821920d60844813820b206608140178d851b120ce22f1c11f0f9220cc1eb406581ee412c10c906b0422409c1059033040a00bc6c28d8900ca0ce6b1b943a80cb03dc825820b20660814017806503fd074625d83a7289654d41e04065806203dc8258211204e0864835943120be3b7410590332a0a3cec03285d50bce41842f190652c62134419c81d08bc703dc8258211204e0864835820b206600bc102942d0bca50e4a828f3b1b0a36242f1851b029e3f34b1d95051e7603fcb1c45e381ee412c10c906b0422409c017820503ce1704a1c820b2066541479d80290046006c6c28d892572178c376827101fe3e440ce8fcd2bbb053cae1542d806203dc8258211204e0864835943120be3b7410590332a0a3cec032820501d20b8416c830d23061c242f385e10c3e4184332963120ca51c4ad790668bc700bc11d81fa8a2317840fe86870c390c16288942d10a503dea828f3b040a00c42f1906106820b8416c963501ee3b74aee831128620c12aeec0f71dba58d41a082e10bc64184a828f3b040a00c4384962b060b417cb18963320c903deb1a834105b208140178d851b1203dc18295dd0dda40ccb1bc5e503fd58c62688065291a1ee44179630ac6b00bc2f19635040a41ac106903303fe1c8c1a082d92a0a1b7410990270602040c0ae838f20b927064e0850eac6b0814835820d206607fc8ce85ea93af06a474845e98bce07fa2f1d5051e7608140178d851b1258d4832963713ae3b749aa83411f9a0b8416c83110bc641ac106903303fe17a4b1dc6ed020258e60ce8f908bc7541479d806900ca00c4a18905f097652343e188410a1e541479d80311b0a362426384cf2c4e41a42f1845d0dda3a4408081a91f21275e102802f1b0a36240a480f5068a57744eb9032ac6f0d0436b86d11b0a362417b8709204e081c10990330b9241aab1ac2052c6705441a355e182a25782b18c069074e0f5ab17c4392c5b559471b562b881a0f32b14d43120bd589e20383e8ac4b01740f3562382a25886209851aac3f06a4b0ed06908ba3a42b0bc19d1f995416a829616ac37008c00d840924a554160788edd00ca0814074802f0062082c10882192066409c83581ff0bce4184a18905f2a0a051483284bb28b9541610c906b040a00bc105903303fe179c83080310422409c6c28d890bca5254ad4943120be0e9c17085d501e23b74034806501d2541483284bb021a1ee441783db2c33131c092550580620844813821920d650c482f84130a36131ca829617ac2e412aa82c0f11dba01a4032820501d200bc6c28d890416084410c9033204e41ac0ff85e70bca17548309495074e56a41ed82e12a0a20c2b0bc143040a0d1ab0ad5ef1d21584e07e802f292a0bdca1c561183fe40cab07c0db2c1b3a44b05c1a3033e3cec07c8f90ac1312ec1e4905eac0f00c41d28123098e0f5ab02c3a908020f22b01c16b1f2158062c1906cabff143c42987ab0f7657ec76e959d02163e44005816b1c6e57f606580a4abf705f40b48e371f2257e60659564abef1c942b795c0abbf20f441d88230f56577cafac3ef07ad57ce1168088abe305f471b55ef85364172af6c1af1d2157ae26983d6abd303c409155e7844e45baaf2c68f0ef9578e2ca906cabc308b41a455df801e0292aeec20b040e412c1809026a8b3013ca2c42df8036008c04441cd839a0b7aaedc0190042022217bc30305ee1bb2aecc3ef08e5553e3d5954eabaf0eac1e545df912621dc2ef542b907a20ec3de87ab2855575621c83c8aba708b430d55d18d1617b2ae7c133285d573627295c4a8631034a1847a380721e8aae5c039026e0fec3d155c9874e175c1ec55c7811a0292ae2c1452785570e01f80dd0111115622584550ca95706347877eab7f119420e846328c656f634993e4ab770dac44251f5a8aa0dc48fa55b98de21d2aadbc56f272956d638d8329225a46e2a27c383289d56ce1d683ce88bf116422f865485270a1c1498654ab6303b4ad7c4bf28b956b625d87b9021556ae07682eb021150d6041808528691f0620687c0ab53171418955a7828a139409155a58382013492555a3806600bc1e68085022d5686040807f079a567e01981e6ab3b03b4acdc13709725426a84810aab3303e48d25597840e07040ed5595845a08942e655938cc6)))) (q (q (ReplayFast.packedGroup 6 0x3a442be81af20d109ae0a78023003609ac8308405037e0222135c0f91f2203dc835848b20c6053c0a98edd00720194011801b03e6417c20595c3011238dc05e808f28b21eb405241f3809e03e47c883fd007201940f98e37011e032c93295fc83e703e47c895b12c61054e76e812900ce04cc0958137026a3f3479d9065209603e47c881f31c6e023c135905f19ca41841d3815320c6122e207943a84d700c46c28d8908165774a4a83cd0e120d120a9d5fd0f5a20a41de84bf02a507ce76e813720ca04cc7e68067025203dc8358023005e570c202840b20c2417c1d381f310621f6c1de84bf2c6107ce1d395c907b240cc2ea81fe81ef3b74011826b01ee04cc09b8fcd0bc6419207bc26b01ee409c76e8023003607cc83284130bc63f34245808901aa5832245c0230bc63f34209806501d200bc0a2815120960bac08487b90f7e1edc3eb905d091607ec14d960c891740cc95b941283e709acb0e8edd00ca03a400d8031052e042c3dc87bf0f6e20ac27085c30916417c1fb959128da0f0c1de90610b660054203916f0b92186c81985d503e61794353c141029a4ada2e1cedd2c3a09ac018829709c203a403285c320c6572c0678fcd0d4e101c206906128ba417a353c1bd05bd170e07b826b1dba5874018829709c203a408587bf00ca104416f85c320be5644353826d0476460c2e9861f0d564a3a8c1d42323065042353c4110cd61a9c30f54238db21b5c0a0942182d6040aa08cfcd032a03049798e90a30700a40c28fcd018202ec74845c380620f22270c06501d202f407095cb20c5122e0748031052e042c3e188412c3a0194011843720c6572c1fd80c5017a033c748850f24263f340a08f3b099e1344834845d20c10a5e25d84b920be419c20695d484d73b74b0e8e3723060a5c2709065026e5044074810b0f7e0194018848b04d6572cac8906320be170ca11426b85be419406380cb017e3f34831826b1d21504603280e907d610443e587a2891703a409b810b0f7e58740328031017a572cac8906320be170c30f848b07951386b0e806501d2008c00d80310826507c82f94111e7604aca1080890a3602f43d183ed07ea418483184e1291950860958065029e50b47e6906107da51eaa08c4132c3a019407480230036051404480bd28221e8c1f68ea920c1504607c8f91011e006c2098023028a02240338133026a3f34825943b01ae588c8318e91098e13a483083a729210a5e76e8d851b120a5c0958137026a3cec832904b2c52525214bce3723063b7407480230036042ca1080bd018e032c05f8fcd20c63a44208943b01124194135c141029a504479d84110f721f14014802f006236146c4944b04d64adc1d380bb0a220a5c2df905ea84338dc8c18edd01ee409cb0e80e900ca1e8c1f5810b0f7e1f5c3d78023003600c46c28d89014a0034007808f011a3e4474880f9020203fc79d86ed28424194a3e906128ba0fbc82f906301b602240a8904b05d6076c2d994238c3e11f41e5542181d2019408595cb04d6418ca08c45120c1460eb0e8edd00720194018918320ca04dc25d84b920be419c20683c90866418c06583fb25731e84a4151839dba00c4209918320ce12fc82f941f079a0f242d9841301ee409c76e806501d236146c496351e7604ac95c814f02a23f3482580c728414ae676e8d891b0a104cb1a8f3b025603dc81380290046006c01782df0a3602f495c848920c6504437680ff28863e44825808f284656aaa08c4c71dba3cec095804b01ee00e4032802f0dbe139c393831120c207fc8d183ef256e5042b1ac1452c275254aeec4eb0a35460e20991831e7603e40a28f910a3616242728fcd034241a28c1c5891f9a15c40d290688bc7104caee42758976582421c905e84d70fc42f141d184d6190c13a40f79dba460c7e680f7006250c482f84bb097e41940a9c58920cd03de76e80f71e76584cb0e91831f9a05040a9806501d2006c0e887a320be02f48b7945d20c158c60c29066ac2736146c48137026a419482596132c5313acb11561d805e5872a9ac04f0f45460e01896291dba03dc79d813302a6019407480290046006c0178d851b1254d48c19063082202240a29065097658743d180c7018238dc74882670176112c349825384a61952b0ec04f009a41842f49032a307054c07b8f3b01f23e4476e80cf2a0a41940a2841323055416067813300ca03a4a8255359dba03dc79d80f91f2204cc0a9806501d2020403e80bd23064194a82c4bb28731e8c02780490342587483051839dba04cc07b8f3b1b0a36240a980fb1dba00e4032802f1d52146c83084c709d6013ca4a96130f2250e48c1882f0baa0f720a9c0f71e760fac0e8905f07ee0fd48329063028a120c16f40f781ee418420381d120be054c1fb83f520ca418c226948da0d250ec0d28fcca877053c07282de82a703dc83084071dba04ac025803900ca008c0a9943b00fa02f43d087ad270a3f34ae180d71c6e571c748543b803645bca16c14f1f9a4e160d2906908ba58320a9c0f720c2074482f8edd0232006c83284bb270a50b48b781bd02a550b625d812b0096019407480bd0f454e16095804b00ca03a43d1801b017a45bc0a685e59f9a033c181c0c120c6114474840f79dba00c418180f720ca1794b1447cb8196418a2f2c4d1025600bc1d384bb0bc6) (ReplayFast.packedGroup 6 0xce47e680f700fe021c0748029006236146c487bf0f92177c06580c51c6e3a4405d81850d26042c83384bf20be41742f2c29922f9177e074811f0072178c7c8810101fe177a2f1c04b01ee01fc0328029035209d4748906101760fbc413848a8bbf00e40258065006209ac95c45c382d6571c71b448b82320f74af79033256e175c116906a8673012c08c80f700fe01940748031025a06747c8810101fe03cc76e80390672418c067826b0c2e1e443e4882f023e0694b05906920ba3a44979829b08ba40cc95b9061045a0f742eb906a82a700f41fa861681ef03dc07980f11f223cec0a99616862f1014044426b87d60ff41f7906b20c236146c483f507f6417c18b906482a703dc0a3815304d60b7a18bd41f28fa1bb2135c0f31f2203c479d80d713ad054e0a9906301ee00bc1f5826b20ca104c202840b20d6418482f83a7022657ec3d688290bca0efa135c0f701e23cec0798f9104d6418413ac1ab2c3d09ae07b80f11e760fac0a99063005e134413a905f081a41ac135882f0d560f7213ac0f11e7613441f583a7065609ae3d495fa82a703dc0a380f11e76008c00d848b01ca586c832808920be0fac208840320d6418426883a704d620940a984b70302419a135c02f105e1aac1ed415381ee00bc1e085b30b6a409c08981e681ef0c5c2e1814104d6419476e85df0976417c07b804f00924184748840101ae0b7a07bcedd062e03e47c885c304d641942ef84b920ce054c07b906b07fe019413a80390f3a1eac0c2962c8bbf0c5c2e1814104ea03dc835826b20ca0ffc0a98edd00ca03a4011801b0f46042c027804900121efc8308e911056035c0448401077a417a2e1c275062e03dc835826b20ca054c76e8fcd01f23e441ff806501d250e407c8f910972419c83681a10aea41a2181c08f014a1ecc41c847284eb0c5c13590651dba00c418184bb0972417c83385c31f9a033c06390631c6e102413a45c38282586c0c285c286070c0c83080bd062e03dc835826b20ca0ffc0a98edd01d2008c00d85df0112050c0a0904b1f9a1cac06780c1060a418c74884cd08a641a22efc30320c203dc135906502a6178c83185df019e13347e6960120d1178e181906101ee41ac135906507fe054c76e80e90812417c1d395ad105e0f5c135906506064184266906908a63a4406085811f99177e835906507fe418c06780cb1f9a38dc0c295ff20cd0c0e13590651dba00c41818433897612e482f90670802581413a84330b871f2c71b430382a63b74074810b017a0c5c07b906b04d641941ff81530046006c3e188410606417c20080890286412c25ec72b0a290c0e18b80f91f2203dc835826b20ca0ffc76e84bd1f9a541418144bd8f8621043df882b106a0c5c05e80f720d609ac83283ff02a6050416f840320c6499c1e1860108e10c5e07b906b04d641941ff81531dba01940748f3b00960c5c82f84bb0f4612f426784d120d2138483044bd82161f0c42083ff0a1d0c5e79d804b01ee41ac135906507fe054c76e803900ca177c25e8fcd062e178c2e1431787fe1a9c2ef804b0c1a0c5a353c5df009600e403280e90812418c06787910c2e1f143df811f02120ca4170953f2095183625c906707fe00e403280312c1209d42198e3720c6031ca3f94590c2e20bc3d6883d10ae029423c8513001e17ec1ed43178972419c1ff85df009600e403280e90062418420082751c6e031c18b861720961efc08482e10681177e025803900ca133c268906920c2138422687a12906418a25ec0f720d609ac83283ff02a63b7407480230d4e418420084bd1c6e0614ae19067029a12e4825872b060912f6353906108023cec02580f720d609ac83283ff02a63b7401c8065062e412c0a682df017a035c3ce8e910f56571a18bd06108020ffc01c806501d200c46c38d830e560c1425e84af2c120f342d983170972418c18ec43320cd0c5e02580cb28fe1e7c3e28815023e1834307831706320c7433a85de8d4f3cec02580f720d609ac83283ff02a63b7403280e900621a9ca2587c70f8a1eec08584b920ce061471b947f20c6102421996088d4f460c3538e36904f209c0354437886e0f22353c02f01ee41ac355826b20ca0ffc0a98edd01d2467495b86a7067e0b8408492650f71467607b83d3005e46740ff85eb0dbe1b74a105183805e03dc83586ab1e7609ac83281531dba460c0fd928f017e5852947c04b07fe00e4032879124cb20bc1ee51839e76012c07b906b04d641941ff81531dba00e403280e9256e1a9cb0d833f20c60b8406592c28d5717542eb96108bcb16cc2da81e7204d178e06783e08b930a6c97944e1889a117483180c51d2109ae1358fcd09c2418420285e31e76051416f85c92c19178e9c290608b9303547e6845d20d2069479d80f9032113861358fcd09c2418c20785c91e760514b0782de8b9309ac7e684e10b87418c19cc1a52c160ce483444e182a603dc8358edd007201941358fcd019e0fcc02780e90c2e1efc08482e109c23cec0ce81a51f2241a482e815d071e1dcc8d192b489c309ac7e680f91f2206540d0857120d109ae135857d20d109ae270906104d63cec02580f720d6122c83183fd029e054c03284d30b86102c82f83a707ae20bca3f8e370356580a2e1c0230036022406b95ec89c309ac79d814f0046006c202808901ae)) (q (ReplayFast.packedGroup 6 0xb640898310a0c30e0c9d3505fac0a17aa82ec6210c525072825c229248140ce44987f9063d409e1fd80d10f213e46207851a9d53032c1e1946701510f5e26683d69c6f021c04086931b131a1415f4d878c8211a26c2c69308cd360e206940e99cb08a49e483469807171c0f3448f890e123ca2283c893af03b409b93f4938304f43d048578cca1ada25ec13d097920e601e88290f4200241de483381b24bca413c6490ca611b2412c7ab04e91f8e14c86548fbf18f4324826c8f9708ac8ab409d813e027432a47c785ae00d23d9c685083a198c32a46ab8282494a353c3f5096e18364e083bc8bcb1d1499b45e386e20cdc94e92f125d1177e7b8917f0b8705840ae91c48527198c20e92a7052616fe06c80988a2746fc34e448b85561a6a21ec67904fd10de333920c88674efc33786d90eb50c768c787070637190c3ad430583be074a176c43d088219a4a8342978cc608ac3579213087509ae32d949e83eb18f43bf41db874e57aa0a9c12b287d0436278812281ef577caec40d38c2e215c2894091879258141d5846280cf0ea48be406581960c0a00ac0f7002a131c0a98f3b0106049200ac06702a63cec0788edd01ee03a400a906101a604348358227045a0244813904b20ca0baca8580f7021a41ac1109033009a0054830809120ca034c03381531e7603c476e803901f23e44032803108660a5c3ce8e370f565592086c01520c2034c03381531e7603c476e803901f23e4407b808700ca03a4018810d20ca076c82f81f5044a086c82590330e56013418284332c1212e43ce90670f5658ba0fac1db20be0434832801520c2034c03381531e7603c476e803901f23e4407b808700ca00c481381f50866582425c9067087238dcab287ad0f7a1e84ad5804d2096087c81941f5821a419400a906101a6019c0a98f3b01e23b74074950883b7076c086906520da005483081531e7613c483480d301e23b7407c8f9103423f342c7959d20cd076e086906502a63cec0788edd09760edc2fa801520c203dc043803103b6170c3688c090e56412c11290270ba207ce2da8c0283b7043483281531e7603c476e80f7043e086c825902706121cac1758ae8821b0054048906081a7054c79d80fb01fa03dc043803104d6418c069906b07f2526482f40d38062054c79d80fd01f609ac831806701e23b7407b806501d20884113822d2066409c82582eb0122419418e810d0f7e1f5c9ee409182a63aa479d401582a63cec07b8083010e00c46c28d89002a0fc41f683f320ca417c835941f2c2500560a98f3b01e23b7407b80912066087c825821b204e0bac03380f91f22021c03280312b561ee43df882f0fae0f5c00a83a703e6076a048c06702a63cec0788edd01ee020c03f806501d200a40488e91017609dc2ef904b01a60bb4813822720d6175c1ee8831106e20bc3dd87e110a204240fa832d024a1394289906485db024474880f701a6114c83185df2096019c0a98f3b01e23b7404380e900620bac08487b90f7e20bc3eb848b2b2e07ce82f85b30799034e2ef904b00ce054c79d80f11dba03e47c880f701a6089c81395ab01ee034c113902702a63cec0788edd0bbe412c17580911d2201fc01480bb0d260f4c04380311b0a36243dc87bf105e1f5c1eb9597074e16cc82f905d07960a6420e85bf08c5034e83485df2096024474880f700fe00a402780bb0d2609dc03381531e7603c476e803900ca03a483585d70fc60f7400681c7106220dc41787ab0f761f843c881f50636417414c843702120bb47e6806702a63cec0788edd01ee021c07480311b0e360c6c28d89021645f482f84b51126029c0f980d28bbf0244748802901ee01fc05d827700ca0894116902720d607043f1443782a63cec07c833983423e42048c1531e76013c03380f11dba00e403280e9012200541eb8831105e1eec3c880c1018a3f34831810b063a164c832409182a63cec0788edd01ee02441ee85d720d6089c116902720960bac03381531e7603c476e806501d250dc084409182a63cec07c8f910122013c03380f11dba00e407b808700ca03a40188831105e1e343c883a7018a02fc82f9063086e38da033c1531e7603c476e80f91f2203dc041807f010e01940148067026e04d4832904b043e3394112822d20664184813906b0382146c26384e520d20ce40d68e90867302ec13b87e282a703dc041808702a6131c19c81310bbd0ce60a980f7010e131c04183390bbf146c83245c3aba20fa2270c10128810ce60a9804b00ca1344267906120d2138422e844d1d22418c1fd83391f2203cc76e80390f421eb4b0585c31f9909d604682748673054c267906909a2418422e89d682a7054c19c8fcd0b2e41b218ec0f7010e00c425d84b92c120c7482f4275817e02920a9c3391f9a418c0a981312bc641920a9c2751dba054c82f80f31f2203dc03f8087005200c46c28d89035206ac748906920ba02ec23085e482a7177c13a8edd01e63e44025806501d200f40a987c90bc6047a2efc2751dba0ce47e680cb2be1122e1d395f484eb00e402580f700ca00c42ef87d704ea054c30b905f07fa41ac1108227045a40cc813904b03820bac0ed85b32c5509d619c8fcd019638dcb0185df10661f7c0628e9100c603dc03f8065005209d405d905d20c209dc14d848b2bea40cc00a81ee8bbf) (q (ReplayFast.packedGroup 6 0x3a7471e8fe9018e023405287b5016d413e5fe960f218e12dc8584ee9a81a08fc1be866f0a9e1d6c36c836502ba10cc21b95692afe3ba4148828f051245fc8278e9d2c3e3bcc2bd85952196069c7f4504f97d62ff4300904f0b2a066c12c81d3134a479a827d04f1dee3bc4a5c84b71dd9413e25f84b9218e52e48554ee986fa153c21b823f0cde1d6c36c83651dd24aa48488591209e0e647678fe91fca12fc34b8fe329723fb2827d0551db62fac5fe84bf0c02413ca5c9058a123414c1cc8ecf1fd212e47f35053a0aa414c25c8eda9dd3425c7748beb17fa12fc30090912972426a532c54f14c958d6847904d07323f82b18c715280256f2b0dc7f71135299611f837d0cde10dc3ad86d906ca299415293c92432057408b95a117d651b4111822b2c6a09cc0b58bfd0c02586c86683972035586e3009631111620b4a0f84bf2c363bdaa36d1ad28d958d611596350c022ff2b1ad61b21355686437822304b20afcad080e7088921ae32c860110d6507a532c37d086e473c0ea91fb17d658d41558a64ac6b19649f78bfd14ca52be3008679295d21ae435869aac6319645fe86010d3619e4532562fa5d6048408a830cac5b0eac32a56298c8e10eab0fc3ab079d5876114834686370c6c1b253358cf21a6a693c4b91db9218e39d8d2710c53f3e1d583c886c34cd41b04edf9f9e163c0b48ede8ba317342e88401075219a41e44edfa0e23b7c7e784b90b2a41bab0dcbfd066e2b4ab0bcaf7066e31cab0ac7130a0a1cc2b09d609161e0ca45b656118296045ab07c6012c150f9602b83e500695836043851aa607146c671930290c7218c292551b8bee324a97cd053218e1a5c85e50c58c92193432992f8a16b546c2984f4fa18a3d3c26990b4ac1717ec63d50adab661bb2779d0c31de612ec8565609866e0cbc5574fa3892a1492421c8430e593b267d184b91d91580e8d28500ac031c4433a85fb0bb64bdc39754c3a9864992affc73b092a224aafdc337155944de2e691370ba557d62069186abe30d1c18755ef8e1e1c6460455ed8ab6480299ec6f32b7a4cf49af53b78c021bcc32c94a3140a0a9446193b704d957ae203861eabd3199435c47fd84660b240f6831f04fa1f943fe52918d021adc948927aa9671b44a595327847a4c9aaf1c2ab2945577e37c95d5298656f2aeec11d0aae3df2962c565258957662a285612a0d5756300848aaba31c6c895914d237218c48d455c98cba1be42dc55bd8c024992adbc545094d122e33c848aab5b19942a68487016621bc22081dd0845541e253823d05ae07740e9828903ee5144a8385310dae4fda253c4a5232e14cc29a84a7085a00d2252c4a5085614c2a23c4210166511a932c71524c9564611f82d510de0774ac855ab808601e40208077068e0c22ac8c23f23f621bc3388223057e010c03692750bbd560e9fb830a876300cc1d89384aaf7091416a81f92ae307740e9551b8dce1952a85c2d51ee116f624380b328f211142de886eaa1319c4059827103a2066ca3c81e1022a457e244915eaa0f541c3758530aa0f14d429886d7094a0c2c0ee9196aa0b528c3878395298953fe342855f08d1532e12c819aa98b1804a5ac8a51409528e33b8659140a1804a5154ad8652423aa4cc36d04664a7491491a8a53f17e494f5497847619d42fb91cb0b721a6c0f481d5054a1f7c14e549186da1d2c456914d0e3646a43189310a91b1a1c11d82b50cca0a74189826ca90722b43189182a8fb08ec33286548d8f15640ad87650ec618c431786c71179486e155921aa81b11eca06547b8a8a4d0aa3bc7010c024da2a3ac49f2995506633894fd283209c2a36d3c9057e045c0df819a91331d643208898a8d7531434d5467a7be2812988d311237149862469260a8c3156460953aba93e48a49d554258bee4a7aa0bc6012af54da619687150e5d4cde2d694168c9f193c99b47c78cb61f1a933c65b24cd123e022848e8c1b0fdc30640f7819603da033c40100cd4af63879368a42716aca1251d580ae4af28abc36b24253aa61c091568c6f0fd4754448b8cb6122a1a7c637069d14a629491d48d8b18ac36253798e424de2432c55910c94e163449384a89719dc8f643d787e20f5a25ec3ff09791aae02986aa88670e1c2195445826a56aaa21c3f92b9114461108510a883081cab8543f8cca546aa1dc133021550e61169476a86f0844a4b537d8aa64df2450c53d11414ba638892e8a85b102c28d52418cd24902601c227180510d62088434863b0de418e5423827e57a23e0c2270f8117a611085e8a8431c94adb53dd840e4f72a0fc65929594dce3339372a82718fcac15411829251d2a07c0fb234902de05f80b688eb034423a52d58e2e4b52938c55f24e1223638b888c90ff1c5c43f4875843a21d28d3c73d234d136e1d684daa7eb0354ade421b843652d202dc04900b54e9e2009506a73b1c8ca35534d8e124d329c2c72326014cde270932f813e059a961c36b0556484a95bc1a3034a3a7a947c37105564a2ca2a47c7a65e47b216cc2d90f8d49d6211923502ba0d92933d31123d94996197872ea4a71bdc93a4431a8c210c413752418aa24dca91bc1372a11449605985ab08424494221865502be058c1e39236a42749dcadd520d856a4e728cec8bb11721d328c1d14d06a1455e38481e510de53fc120823d006a) (ReplayFast.packedGroup 6 0x3b7a718d40b0b2e3a3a545c70927212226080824102ce03e4444856707163cf476f81a520e522263c187851b0e2a2c4448e7b1c9522263b985750b063962080c3690f0a1e0ca588101064e0e541cb830903aa21745ef876b1c5a195c138817902d63f5a3b5ce810ed50c260e8817106111dae37a8b7f17d2298c5fb86790c0221ac34d84b71116222442d913f27721cb2080c36929621e143c187411cf209c413680b3015e02ac0bc817102d64bcc0b380f90202361c71887730af61dac72c90531b260bda6c3cd871d032fa473dc65917ed39e63c287830cae19c42b38e4a9cb30e647fe4e4b86d2361c71681d503a202bc055817902d64bcc0b380f91c633f541cc8f429c5b1bd47128be914c652bc5fb4e2594c60aac5fb4a8b98fe0aac5454d878dea2fa45318bf70cf20aac300886b0d3612dc445885b0e69349e331917299cb1c549d84a4b8e4e49ea3e0c393110107d66ce935a816f503405b87850f0e2ffa0a3c17104e502de1a580b70f0608fc67282a503ea1dcc3b687710712292c6c383752a1652c495f832f23f605740a3958f25d64bcc1d28f39054a349c17083d706e6204440987bd0f5e1f047184d2782e20c040e847c185c20a943e0817903a238940f080c9014a0d1c005812902111f063e08151068e021c1e88e2d1c9612fc6934e4b9cf606bc7924e2da03212fc80247c18f821fb425c8d279d0606bc79647ed9e5606bc74047c1a03212e480a43d79cf23c840d78ff2874b0e6472c4147aa16057415291fb047e0dd4a5882e10696051c3f685950b1e165c0df81bd02d605a4979812103a2392c7c78ec906e64e9c3e083d1079e204440983eb074a208c41a8d272196430c1eb90b69a4f0a9425c90bd25f2034423c47ed86ea542c170834b1fbe0dcc40987ed0f5e349c76781711c5a393606480a89a4f3f7c1528039020a0c24693821b0b0e162c7e38fe72596013410481370a161e7a6c3c2a506824f1c1bd806702ba0d740a38d8702d2466c08b96371f89361e0ae91fb06f60d0411f87451b0e16542c781bf037a05ac95492f30242504c335870b0dda56cc7648e4b9dea3b0c0d78e4c9b0f0d047ef8ecf1a86349c2c381791fce09c425d866b1fc61c2c8564d27a122066cacc80af25e63f120a3c399213206940d38f492c723a62033c37b1ee20b7469380672336045c0a3904c80cf3dc416e86e906f6361c2ca858f0b2e06fc0de8199024202ac05d8e4b212a08fc3a28ec900ce1192764cef3097212fc8554e4b9d923e826c3c1911f023fac05780ab035a02ec73b4d2787323e72525cb670556292a0fad32b19ca0a943c18341278e0dec9df888122d658d436f81f525513396672837b0ace47f2672c7831e761dcc3b8837b1c9605746938ce5279220cc0908d872b223bc47ab8fc49fab3a0c79681af20313d5e5fd832f16593a961cb8e599d4a3d5c0d38e589d4b06940d18ea49f8b3b547ea4ef1837e05a415f81e10611361e79d87830ee61dc4725815d1a4e4f24090883319ca0dec11f93c71f8a3f542c7859702d651b41118d8704e53bb677684b71de13f567f58f1f035e39da7e2c7731dab4adc7a881a71cad3a460ae93c9022e0d740b0837b0ee208fc3c1874528da066c0388079043a088c1158261238a074c8bf91d1006a1c2c1d585ce9d1f1534059819a9a4f0d740ae837b0ee21db43b9823f0f060d2c8fd95fb05c252c47478d2706e620443de8e911daa3f142cb81bf25524bcc6c34fc59faa3b340b8811503a2048410d8f1d165a0c647e24fd585c2041409a830d02121b5c0758f1d23e2469427b8fd5274e12ec7e84e919d223ce60b5935503c2074276aced51e7157ee3b9878306824f1c79c8e8f1dab163c7e54e4b86f63dc4a8594890dd20b741a093c71c964f2408b81211daa41342c7946d033201c403c80ab04c200d4212917ea12b3bd40d58ec2a09b3e047f581ab1e3d3e3e7ef85950b1e425425c90969dab3dc416e950b2792045c374837b291206dc0c8803f015e098415f917f00e2479a725d3c70682392c7e585950b1e06f408b90529c974f1c1a08f8e9c633b0476a81af1c9538967188e19035e389279dc78326564efc44082dd1e760d049e393c910663a6c08b8121209a3d2c0d790a4a6570dd4995504da09a3baa8b5c583209a58d40b98eeaa0d306747a550578aca4f0a826c5750af6428c25c90a09e770d049e3904c9d234bacac792f322d53a3e7488f3b25d6048482b807d034e4bcc7474f3ba0aa57ecac792f29d230e5c83481a5034e3cec7489639824258de03e92f2a2d745ac78e81af1ce957ee83281a5210f069c72a4f43a10e06947a14f39a0ae57ec79c9055035e3f2ca7c8e8eabf75664090813f20a557062b395c0ab4707b4b00558f80fe01f41a354b9813211a2a55c5fb0d354f1e8638b0d06522daa863c32f2bf5419e23d8468a0cb415c74a92eb03463d1282ad057034a3ce2693cfcd0b1e419c7e6859502d2349c832504f8a6614d4375865306c90ce619c90689f1f3e3c0d090569fd3325463f85f919153ba63008c8e9d3b1b7429c4e3d87124f1a05bc789016e50345fc40b7816e29962a7944e8f6b1964a5540b78cde0df411f8a6504ee0d04b09854f086e1d6c21986d10db20d940ae8ee9022e05a40b880850106052c13982710c3e0c4cac78291051e17b4ad1940d209e))))) (q (q (q (ReplayFast.packedGroup 6 0x494a261d46f076e130a29ac1550a6936962af853495ff0e541cd8ff490d71a4c23144c38dea173418785f5020a130a421c713228d1fd604280830c3d130e42184c28963150c3ad86d724e110f63f881f5901214943199258816f005405b940d165d02de00a86950f120e1c6d28f9306820054b0486950f1202dc21e823b05921cf4337854f26e607d40ea886f04da12c4847836b15a512c6158854f26e608ec38a957f0cde1cfc34a86f505120a4432a8f572c3e583c30a92651b664334858889d0962224a0fac7150e7a1bd43da8aff06d6494c0fa90970fea12ac4538730887b0d04b0486f5071a423c1b58a3d055619e42a7937321462bfc21e84b110d53e4e00a86951f1f29943c44f578cde153c9b9875b0da217b4af585f29b4b02dc00a8b1d0e2a0cbc34a87890dea0e3c2a7944f15820d041618da51b42428c9b98bab28ee228c44e8873112612c4a0f4f4386d652b279cc71d24b13cae3f2886904fa1a6c0f4936a88634d3448e95f508613b262a680b31d923ce277ac233055649dc1a84e998b4e1c44aff4e4b8fb21e4a433c5f51239057e16b8f2a820f1a2439185ec802b02dc00a878302be3bd40838e988fe31cf4430886724b222ec1a7c63506b1041e3c1810702aa056c7a1834f02aa1e0c725434f86d60b1419b86f50e2a3d5c1cf819d06421fe43ff913f0fe2229c8d482f30e6212bc1a74f578e2a0dac16283370e7a207440d8a23227e18d48d44a238dea531a083c2770dea1e143c18f3b066e0b141b593cb101245343f9925d10b6206492982f3073a0e7c066820f020e00ec19b86f51eae288c9a387e90e2a49941ff87309eaf041c37a8f57281a2cb27abc71524ca49349434e999d323bd279ec40b07913a663c287831e7a05540ad8f43066e38b474c4f439c5a2bd279ec783218e1e143c18f3b06d64f2c8a68819073a3cf41558eec9e7b50345314f3ba81a2b4274ccc6d25862a12505c5450ad100563c1801502bd0f167548e8282bf50345fd4015816e00541e28ef502be0e0411d86910f0a1e0c3a08ef31d32282c7928a2514425762779c3810ce21534059886f2ad2065c0cc81e503ba165c089940b088a107c21180730799282e1c086f504761a443a08e831d3215842a28f250a661244ad595d9129e10f45054eeda81a2fda0afc3c51dea50340af4ec9870206f408a8e8e82bf08ec34887850f061d047418e990ac2151425283cf1eae48ec0af85450ac20e041478ec900ee01bcaec4ec9ac3a04847e2859502d238c67648eed1de50f163c18ef50f0a0f1479d8e3117f53cee3c18a950f0a325433c82a502aa2a54119838b16d6469c40587e504fa07b464787232b813ce6338864928c653f4ab481e122bd3cb680f8e87035e3cc2795c23d2ae13bc6320865304e50f1677a838b0f0a0e043c18ef11e4a0f14718c3810a9a02cc0cb8597037e51e415f81e129f90f169e4961d078a38c2792c5610a8a489a778c83307024f24b0e8ef11e4a50347ab4f259fc23a6c0d381a3214a415c7a54f21883a419a77ac7831dbd0f169a6891d25b639e4b0283c5230e0b5c9c24edfa81a2dfa218c23b1d0619c411d85ab269a07942184e999c623a0e2d5866b269a58b473c47e3883a1f8c8334e4b9c5a2d4a00ac015016e392a740c24303f2074a725c7850f060e0411d885d29622dfc73d8e4b17f638c65fb8bdf0dea12547184e7b808600fc0e84e4b8a8a1a4411d92b10702576491d4e3197d22cb421ec5a50e7a0b24b184015816e005421e40ad816202b405d4e2d8ac238962a28d87884e14d2431c6890bd91f7e0f485ec8ed71584a7b46c9a8de1b242e6443d8f060e0421e8bfb070210f43c187df0ed6298a3efc381087a1e143c18bf6887b1534059885d087a065a3b5ce251b0e0e043c187df0ed615842a285350c82194cab4899d1c591f7e1c087410b5619ac0f281d10fbe02bc04c838b1d263e4c0d6856720e51dae33c82330f061e1472c8bdf092a1dac0ad85671f263e544318f970ee2162c20b855708c62fa45e983e70c0218547cc4d8787021e0c71888f111de361c5314e3187021e143c182ab144a28846c38bf69c5b0e042b085450a6a129c0ee94509c4b0e043c1896f12e22dfc6c3c54d0166542442e843d8b2e51e200ac0b7002909061d686c8802b00543c18a2d145e0e0412085610a8a129c16b8d8684831e0c1208bfa86131c4c9bb4015802a15842a284a502aa1e0c3c283811c5a389433c82ab1cf62dfc21e8233064e0cbc72583550612202c0f288691cb238c434d4e7b870215140598421288e0744a0581e5090a0f3221ec4a50dea2dfc21e8e79a69a2474364c40d079110f672c82330556057c21e86c89cb319645f4443d8556202c8a687e5103210f41d180b5034e4192364c2330cf205541ac91a70d9251ac718c60116b538961c084a502c623c44778e249c5b0e042528163144a2884712d19705b2361e0ee945103a214c40b886d70621040623d944881ff107405a9066802b03fc3c18785070209046c38101064e0c2402181d51c4a00540b38e2d005a00840558657294909061c0885d0ca60904718811302cd04066c3810117bd361e9a6891d2962103412083c9111300c40b341019b0e040440d8e25073904068eb913f22b62dfa07fc3690202194c120816701fe03cc5458e3111120e54725c3970716) (ReplayFast.packedGroup 6 0x22cc3f9890089871dc41c48a83251e16a4579435f8df6196c29e874911721e641af8b2b0986159c3b7928f10ce29223b7d32b1555130e1c484c3251e29221afc23f0df6196c29e8749115a47e424a874106be19c446d85530ee615d43b7851f2656105c1a08daf0ca9236e1af823f0df6196c29e874911661fcc46d8371120350540ea91cc91b70d7c37d865b0a7a1d2445c87991166125439b84c326564e74581936f05824efa261c7710712130c51d85a986ea5642261c3890ee20aac1d1839d036e0da4ac8854d016647ec244ce91032d121620b91bc86bf14f437d865b0e920d7c1a08acf06e212141bd94ac890b0e249478a6086bf22b48fc84952656542c1c481550a42149453086390c5e16a2033c01500ce12241938337065e236c1af8b170ac249bc37584910dae1504252867108421504a23940b212e011424287130a0a0a341e6890103ca130a1afc8db065e0cdc193835e96af19d42fd87110bb50d7e32d86fb16ae22d4adc874906d214ec6a0856106bd350682790910ee64caa5abcb570ac235025abc86921564cac55148db865e236c5894a3f86ee51ea46dc32f066e0c9c32d88db116a22cc3f2880510d2216c84c8561214a47fc32d8771147e0aac33c95d509161a745ab85f508de0a0405a84ee96af2a9c5ab82d506ea4b6a852c6fb0cea17ec38885d909161cb442183d30a0642949958aa10e4a5382852c76d0712538452150998cb60cbc46d88b510d2201419b8327213242ac2b390a4a1570e245228aa32baa0b541ba92db16954296995939d15dd426611f865b0cea17ec38885db09161a6c0f482a5148a1a441c4829c891350342445097a8ea25844af828ca12b258c55b8ea917354246a2a8aa2a09f196cadc945506d247f449c8aa31d9256426a0c16529ed0d7e11f86710e82108493790b50dd61dc41af448980ce00542448b130ace196c37d88db116a22cc45c886910b61e642e6904f147f2c9c6a08a3ea09f5754155848b251e0e742fa8369209e161c4c48ffca0e719ac2e7504f8cb60aac33c928f07461a740db846f0b3615147fecaa3123a2d2a46dd5b906d22c8c495892d28f5122603384890ace236a6d8c69126a1236e38a80150cb61bec46d8f950b9a56f493285f51b621d24459925d16e62de45bb87250d1217b448e81e9250e2ac26d8c53b12b22dd44ad8b7316f2129c3928689273a17b40fc838a91b7196c37d88a3113a21a43ca874928aa14ec4ac8b7512b62ac425384a502be39e40f48b772c0257545bc81f914991226033801509121dcc2ba85650ac24cac38a8737068236c4459885b1f2a2b941b888da9b63515456348a78a8a0594a68448980ce12241bd91fd114e151452d4dad8a8a26260b2904e91b70b0c6d648a7a3fa236a244c0150df636c42fa95a30cf20aac38a865b09121d2445a88b311721f9492e879913120e72244c53b0df636c42fa928f2b4619e415587150cb61224451889d1136229c3f287950fee1e64adc898987460da44c486890e4617b414081e903460c8a6d8d4c3091526265ec898b131251ea244cf9509122b142b48ac69b3b0e6c7fe4d418e464e5255dc0ed0211131601c803d09890efe41e8829077d0a063448723050217b22d4c2ab11721e6445a87e50b5117362fd87110e5d019ea0680668b530e8c0d3827e89130cbcade92651f2a17d42fd891d17964ed45f14067802a12242e6806716261bec32d853d0e9222cc42d8495065e56f493283411f2a17d430585fb0b522aea656c337251d2e9619b839c8b531c5419787f30df61cdc1b88ce505863674a0a8dad0b52063c0ec858f195a1f546a087ad2acd2aee55a93b51575019e0aa86fb0cb614f43a488b90f3222b4459849511023dc41a087730ee20e241608ba5153a0dc419b806707392e9692e8737065e1c543d38321035636c22e6c6fb0cb614f43a488b90f3222b48fc88b510d222cc24a87370a4a148420b86330aa617344338ab119ca2c4a433c37b23f917362e68ab1149a0dc419b82ab0739173639b85cd147e575434791b31649173642d95bd19ca2b2434791b289131bec32d853d0e9222b48fc88b310b61d041c084890d2208ec74185cd02aa542c589832f2b7a49947ca8b910bea17ec9da8ba48b9b1254290855323fa2ddcade8b12891312240aa950b149a0554a8586fb0cb614f43a488b510d21732244c6fb0cb614f43a488ad23f222d443484950a4a18e43178489149a1736aea848b10ce2dda244c8b310b622d43a0823f26561db43b88e83091228fcade8a5c891321a43f295d509160aac13e85f50bf607a42f68be2851b10843a1854d0ce202cca23931f0afe1224242926f094e12941e686d70dd608f40ef912504de17340e9822b05193ce62bf8485094a0f3205bc5a71e710056a068015016e2ff2833d14d27311e4e3f087929b4b109c6d250658e42496282bc54f0f11414e15a86630d6e4066059931f28f21114137841f2861401611983549feb0e04059947910b902dea0680b69fe706741904fa18abe129a05bc015016e3e843c38bf89b5b1bd43f9885b14460bcc39884b91b593fae6498e9911393f9e24f86ec9fc747e48a6915a9f8f06741cf4fa1802a2ffa421c6f510853e7634984270abe129c12190b49f33067c1d04f958dea585274cc6f51d313e4e349921e9eaf1c4c3974db386d6)) (q (ReplayFast.packedGroup 6 0xdb40338785162e10c2635c5a7274903fe1b680fe97df1a1c1c941bba81a06ea4d1c41d0d0a198c23192a7274e02b421f499f8f7a20f23f3c23f10ba502c15a9235055f0e4c9df428d828648620ddc0670f0a06ecb098015162e1bec39b828d0e9a22cc45688b924ba47e43cc839f17fa2f845978ad30e2a0e8c1618633064206744a3428d86e22b4a0ddc0670f0a2e0400a80670f0a2c5c34a86fb051a1d3445988b910b61e645fe8b2f133e268c197871524ca0e7c1ce8731027606ec10b850b0f421f9c99582af04ee0e4a146c37705aa56ac3a2801500ce1e1458b8be1134a0a3434382450cca542c2ef8e8302aa105c5f5894716cb46849964b178a7a2f82555c36d0e6e0b24390862522a61d2a524c2c90df62922547c2d90dd902de24980b68d9718d436583509493124c6d64a1f83aa0a941374a1d8a7a4e5a4a3c53d1f4522c616a92e0903f33d46eb428d86e22b4c0f1c3932655019e00a87470f12005403381e306da1bec4a3828d0ac2207c635428d928e0db437d828d0e9a22b48a684ff18d62d949af81550a8a0b24a68853326ea1244458428d943e287429e8bf5051a31aa4a3c36d0df6251c3a68a61268d251e9a3894386da250c4c486292b71250e1b686fb065e1c5416491a913122024adc885b0c4a12ac39848af86da1bec40fc53d08632c5c3a641e3802a019c40f86fb06da196c3a588ad229a47e445981e30aa615942b0843109fe2d42218c36d0df61cdc16491a90c6a18e48988c3b092641920f1c6fb06da196c3a588b50fca21a4456914d11721e644a188b3115e10c4524894703c62d424a3c36d0df64d7c4a3815509263c946d78db1187529269ce87f306da1bec39b8d4105924d7c8d48155045e3c946328bef26dd10c69ce86fb06da196c3a588b50fca21a4456914d11721e644a188b3100a21cc3a0853d092a251c52486910efe1c3445882c515562d7c2188381292e2d624a3d39d0e6e0b249b788b1151e1c34348877e915f1bec1b6865b0e9622d43f28869115a453445c8799128622bc7128945128e29245a885451f322aac9e581551b0d3e661c095d89c4b22bc37d836d0cb61d2c456914d26be05547128ce49d231eb4ab24daf85922a0c2a2853329a2124453c8dad8e4222c26a0c945128e2d441468b2a99cb50345ee4bef8a761244259853317ba3bcc579832905e52c5e27f88ac9287196c1b6823305564eac33c93e7091609f48d483a1073a1a7402480c1041a250c09c833d07fa4662581c72d095a507a530c36d131113fe8a691f906da13fa523c05500ae17ca521c65304dd28ee1558679200a3e649f348ed8cea52aa40fc8ed002a1bec033836d0cb61d2c459885b103e262451d857b0aca15845a085051f2a435c19b8381154528ee37d836d0cb61d2c45a8869115a45344c48a3b1166216c9ce8a470c8e1a4452192631489291e9ce86fb06da196c3a588b510d222b48a68989147622cc42d88730e821dfc3928a43047629845a68b03168128ee1b6900514760554792481f802a1bec40f80669487291c5218b038bf6210a52fcfe3115923b600a86fb00ce0db432d874b11da262452f86fb06da196c3a58741116a21cc459885b0ee61dc41a5838b047629862a28a61281a109c592866b21692986300941f10860edca2385691641297e37d836d0cb61d2c4c4940d164528ee32d93ab091657542fa8ffc931322e43cc88ad229a22cc92e8901865e1c54164935f1fe60e7a476c015115f1bec40fc36d0cb616a63a588ad229a47e427fc53d22b503fe38a93fe80cf019c07f8489a81a2fd207fc06701fe50345bd4339865e3e5207fc0ff06710e8e38a848881ff1dcc45780fe84ff03343f440ff80ce0e2407f940d14bd03fe9a3832f0ee208fc3a080150df61cdc07f88b5116622e4402885b0f323e5493285a9073a0e8c1b481b709fe09fc8fd44ff8bea13fa2d4c0150ee24d1c19786fb01fe22cc42d92650bea3e5445a8805047e1d0439b82a523f613fe5ed8bcf092a4ed45f685a7253e33942d444898586288a07fd347065e1dc43b9823f0e821bec27f82a511da1d24996874d0c5218841b483710b5203fc3f2881f074606dc13fc3890ee202cc2a69591091103fe07f827e91db14f446dd40d17b513fe11f86fb09fe4cb43a6837123f616a65668e8317c913fe29e91fb17b5078e2a2923a80cf005403381e3098750345be41e383c612160b28e2c86bf0594a8541e383c60ce69df86df2b81078e11f835f0cb61bec3b987710712078c5a88a490a7a0aac3a488ad23f20dec242950b06ca2aac37482dd06e247d40db83392792048408b8ea5032209849f94485892a251c4a2815502c2057429291c5090a2caa0f1c3890652078c51d83752b2229820f1c2ab03c50a060aa950a83c719e41c4865b0df6130c3a491c1116a22cc45685f50fca20148fc838909860dec33c823f0e821bec39b81e32a160d9457984ff05821ba424a865526de105c58191310a4a06b414041e386f608fc0ae85a923f61534ac8886f2b42078ca3645a9959e055448e8bdd092a14845f38557284a2f449da8bee89870dec29e8bdd2b222bca1afc35f0ac247fc2b083890cb6130c45c87990b5223ac476876f86f651ea2d4c2ab073a0da46d644c38df61d2c3a483690a7626221afc35f16a208fc37d8bdd09864cac579837128aa) (q (ReplayFast.packedGroup 6 0x120457755958cde418244cc5431131217e1a0832f21511f660e087d88d8f217c8a086c6ab230cbc190557184761a1c15a829caa53194c14f54b78e2a1bc48ff4aef8a8a52da572cae514962bbaa84c0cd07c11f663f087d903e24ba40ec54c78e2a28e456e832f00ce4994190831f0b9a17d426581e915b652ac56a44af86d257441648715065e1b3c92e832110320e7c0ce935f1176231c0d293c485ff1bd403384ab095e531c17f8f04a9c30e3c85154c982aa14caa63c6f5065e019c25590cea6f70f9c9bd54c38296064aa5bc55f0b3d47fe16491fea95f08ec14f54ad84b605442ce54ab8e4e1a342f654a9923a311212dc59d1f22167a125c24b04b61952a52c69b0d32409c3965497844e4982a3ec0f32c2117be34085eea7071534243859ea163158c9c1487f8bf621fa1a6c79526920d343a6456b8ad642c2a24d05d2621431624a90c49de71a4c77953ffa8921d4a908c7150a0a155c908519d8dea46729b3c02326cd07d6164873b02b64e640fa93fe9d3b15b42138e9d217951de07d8126a6f3199435a53778aae4e92862c53d26ee188c31590c50e91218e2fa81e910c54b869bc855b10964b82933c67724cd1f7e34487230fbd51b6340930ea8af196c3a4536780de045a8c2c22923090f8e2d2936726590ed61f183b4a89b011401f8442a3b3172cb0291d8a8931b5c29853e7859214c429b855302aa4f9c3b1544783da202492e831ea6f3156c9bc54258cc21c1482f541da92a049a9cfd13f0f2a4e7c1a854038cee1f1aa00c15526714ffea948358a7ef14741ac53e7a2820d629dfc72707ce5374acc8500a77315649d253b183da2d5a9d2c2c90e7a12540ad93990a4e453e31c8633229e223a9bbc7371126496445f88b326ed4e66164815b0fe14e562fd85d891071c3c44153918b5a185470b530b8ab64c2a9c5c67f04665072171c2e30b7121861c2944c8a3f4964430851e960718042d2870f0e721bd446188c110e6216c5819258901b056c29e912f101a22ec3cb88b90ea2189c4a341b18dea14343988139025e06c29c2c56902de44f29c0c64904e14ddea018748a6eb44ac8a694c882c7058c2168538a6df17e44465315a76a4c54a6e536b8cca09c29a4d1d70f2a4d244a3530f8e261414249884b10b613549878842a6a3151ca23488586de221299ac2c526ce527a97cc195033602540b352e1918221b296dc9430e99408e1cb90170e56408a965d0e521d61cac84e52b781b64bca2b5c6470ad5431e86391772161213e33087810ea51ffe3ff884e85f70bec37652a78812118a2b5c49f0ad614e294fc6530a6d4a4619782c91de949fe1f387270d164c021b3c3670dbe1dfa82fc68120bd49de24a9270a0bf184482f85caa4e3056c2ac93ad0a41498e1149354a20b3c1488d84bb2209494e0b28360a49b475c9c0523588fa1ada85bc495065e1c3c39c86f52bfe40cc44e81e9216e4992362c7390d89487e164836d23ff4174a4850d78926435a8fac36d14c1429637a90a4a1af435c365c73d227e1b2a8e8c5552269473633f91b8a38f22b48958a04a34f05947b851a586da0e0486d51a182b61564403519d8c02507c25b872ca18b52a4456480786da201a74cc41708fa1ecc84b843b01624e9c862481d8e1e1ce440e46cf90123a62362c6c50d9e496445d8e9991825322511d1e11d3222fa40ec337058a0dac40e8a230d8b18d4362481d86d60cdc404881d11824f2c1cf81a1278922168ce8884a3333a9c0d38ff6a30f1a1c8e35173a1ca437c25d8efaa2d71c3c8afc5592269456e343947ca28f0a4c95151258cc6011401f9090a1b31d0434891c6a1af22747ca50cd82ca4db2865c5fb05564702863c7250ad61dea861c08128ad42f62b69154a16f17d493d50b590b6210a124c165049142c62b59202a15b43a475381af1eb1268e23e89a28d971b2c44950ab8c221ada852c4950a7a03fa84cc38120c9425e331847d28913f8e16a83771fc5424623e841d087d419615a823b10b9414e23e841d263d413e1c082d5047e177c43781dd24e94066aca93f6887b1cf438a82c9087a4d7a04ec4e1013a059a7f9cff300cd3ff611d886e9fe73e8c44d4fe387124b727d1c715296d3e6639e82c90e2a50040334f258d1217aa779c66f2afe49fa741c2ab266936c620583d09b5f1e6451d469d855619e434e4dad808a010c2e941bb8bea4ed2033c7152715005603381bb1a820054033878517f900560dd8067002a3506243934094c3250c530874c802b06ec2a280151b490c262498308802b06ec033801508631a1c2a287430cca4a2411d82b525623e7200ac0670f0a06ec218834b072205542a2801506da1bec6a0874d115a453480290d9279628f61c08a3c9a83005421880670f0a250c5974c6982ca0914458443180ce12042184a878a8a05946d2443183764d040dd80670f0a2e044d089a50edd06ee03387851a8231cc2188487002a06ec2a68dad2c2e2bdc6348a870d0e414a634c2c50cc60db439b8233275656ec8ab86210c46202c40482a514461f9480c870d0e224a446344dad8862153403387851a82121c00a81bb06da36bc4568dad1b622a1a712c72d096e16da6d8c2b51fe936be4fb89f9253a3aa46304dad86da4534802815519e9350600a88af037533d62a680b328f23bca218c0670f0a2f8400a86fb0376) (ReplayFast.packedGroup 6 0xdb41b5836913ca278ca838aea8fe30db41b582ff01fe0cc400a8633095e0cbc37a8af5187a501c2828f990b4a36dc7038c5f2c462472365c6f50e2a312c24a82ff01fe0cc400a86830e821bd438a91f7240e1b6c3658ae70fe11b2e1b4834b037a0e2c332915b04764a2415a92b10d6a1ae4a4b94508c671594a6040ff8dea03fc530889886b3151431940ff86620dac1b6835916221b2c07f8c748d970bfc19786f506621c54164873d092a1b2c64385a52bfe40cc7cc889d03d2141493292e918ae17d45258c928d971bd448e85f50c223fac93246338e2a0b24319913f0d964d7c24894c89c1f08cc1a84da1923a17d4a354c4b8aa64e92572c74d273e22b43fc881b229a24023f8c2c90b3a140c0338f99113a18d47078e15227e4fda319c32f103622741cf8067036e576221ec331002a125419786f50e2a0b2439e86cb0ff2206c44e8321073e019c0db8503033a10f43f883530a7620242ce92590aa618cc2934359802a0da42a7835885ff12bc17f80ff8a8a03fa4a1c36d260e1d3207fc4270abe0cc400a832f0dea0b2407f85691b4a14c40aa84910dba42f462b8f95069f141444e8f99227e0d3a17fcae5095e1bd48fa8331002a1bd463a923f297a30f463394070a0a169c7cc40ff865e1bd4164836d128603fc9cf90cf21ce227417f834095cb1bd438a849515ca2b9e29d81f495cb42941988015095e1bd438a82c915ca48fc2b394bd15ce227489f95ff0c6a383c9fb8e1495cf0cbc37a8f9524ca313c2fd8c4a95cb429444cc331095e214ea068bfe895f153c25747598dea435a257c331002a12ae1c383598cde1d62198c4af095616e442986f50e2a4ee4255854f06b20cc45028853103a2bc4a2784aa90bf0ad414f485386b212ac198922f140a12bca3085b98cc21e1c29ac54f0eb10d662558331245e154c38a91b90c6214d437a84270a860d6229ac4ab066248bc2a98715237218c450284af084e150c44c843706b21e1c3798c1c8957217c29a84ab0dea1c5419891b90ce618ac8f0922f140a0cbc2dc82c90e7a31b464584950aaa40cc9bd8c4e8b730b24198922f23c21c548dc862b095614d48e686f5090219cc31084af10a616e45428555216e1c9c53d45b98cca1bd438a823b056a09b442b90ab03aa17d493288a3113a21ccaff85b918bd214e9dc8c668a6b151425586f5066248bc2a98715237218c421383598a6a0d62255c85f0956151442f885309570cc4255922e93570ffc1f0485390be0cc491785690ab6302a255c559182d0eb633087870eb10cc61d68a65075a19bc25783310dde55f2198c3411182216c92e88bf0eba1c54164834b09560cbc932831f0bea07a480c8331103a288caff8f950b4a368457393a315f10cc680c84ab075a153c1d6866f095e1d643c3885306622b72429c2c90e2a230492e832f0642216c42944ab9182216c92e871505920cbc932831f0bea07a42559019135620747ca8aed2b7a4ba45728af09357230442d926524ba0b2438a832f063e0834190806702620ffc19288c70f322b5c4d5836b1f420e74a84839ea0330eb4257854f086d0bc61b582f08957230492e82c90e2a0cbc42d806706820eb433784af0eba1cf41a58549086e1d6480c8787071e3684847925906d612aca638ad92bc62b7280cc34b29c1214e7d08852875b0eb442fc36d296d216611e81fa875b230442d925d0e2a0b2442f83ad10b20cbc19090191f2a582280cc8c110b622fc38a8c0b0dea57fc93285a50bea52a242cc8c110b6497438a82c9065e0c8442c8f951f422b8242cc3ad15d6207442c4e7987520f2a582d13f23ae4eba399c2b50d6d0eb642f82c90e2a230492e885b095e0cbc190831f023207a458283ad0dea4ee21d6c32f0e2a271c4e593690dde1bcc61081e5123a3aa49a6866b0bea39e4b028733075a140c27e86df203252ca9b4c32f24ca17d448e8c212b7a4ba46178a4b18512c16460925d05921c54197831f03d2217c42d88bf0eba0d2c1a093690dea288caff881d24ca2c146d085f5274752ac1c65369898e216642f8ae110a722fc89f88c110b649743f9871505920cb437b936906420c7c39883ff041a04c4287885910a61eec0a982f527461f6242fc8c110b657d442f8c3d065e3e5460b4fa18e2a0b2437b836b00ce132c362485fabea230442d925d0e2a0b241978321063e217c0f485452c12057c7ca89e513c63e82b04c11d1815217e197885b095e1d741a5834110be0e34847836b15c23e54575485f8eba0d2c42f878924ba0b2438a832f2ae30c7c0f4838f2ae1217e1c7885eabeb230442d925d0e2a0b24505832f063e07a460b86f5103a499457a85f5123a317cade92e92bea31b2a86c6650d0e5432b00c36b213957ee3428466abeb292c63354d38e8616b43469174a1571a0485551f38d6e10ec2fa94d2921715a45dc49078d0a47ca192c04d00960c92198cad9120e242c50288c110b6230c439871505921cf42d286f329465314a4d941f29b24964068833306620fdc24b83e0a75f4ebc29355eb8bea52aaaecc5030b394f9e37b9368912b4edc56c435985921cf41ac914b27ce20243158894a9b31bcca6c55b390b61b3a779c73f1de54e160de8545084e157c3428481270a118c6718598ab47568c28d537b83d24deaad1c663090e104c205962929dd568608e8c3c95df)))) (q (q (ReplayFast.packedGroup 6 0x294c377889f069a431244fca5306da294c38787090dde1b5c988889f0cb605549d293392132316a67ac6d716f20db43638c5919ea22fc89f8795277a50045f14307860e3a3a79cc38122e933d638786d723c21d8c62c855324a90d3629e834c98ff157c92a4a5d8e121b5c5298c7f14ba156453e4a5d8e12294c36b8c7f0aa649bc52e4c7f8e1e44d453e8a5d188b157c9374be98e22196c2fd94ea908f196c5ab88470e912ea65ab85fb03de1edca524b5b802a49aa577d38515dd294e3848707281a2fa24b3c53b26f61c2438386d70da61e245d490cd16b618c4310867f12ce0db4adc88ad225645349e283550aa653224b3c53b16ee259c4b28f9d14a52ea69bd87070f1214ec29e870920a62f5a5add37b0e0e1e245ad853d0e1e1c2417091b9117e44fc3ca8ba913d62f5c243932b212a33d40aa93bc97532d6c38791b9117e1e5489f88c110961bbc29d87090dae43345d4836d277a51240aa86cd0a664ce4a68857b0b062f2c282930b1ff52ea65bb896712ca3ce25adc7070e121bbc5d48c450a0a156c95e8b5a97531c1c384939f18fe4dec36c92dd17521f645ad52dd8a764e341bb92dd0c8619243298be9090e110405685631e41467646188c110e6216c8ce53a596ee03fc59248a58e1e229444153a396ba03fc5d5539fa6f61c1c616c6950f11309660e8c2d0bf230929c8d4172a794e0e6178c330c0230829bdc6d12b814da624b815b0a4d4d6e3ae8014990717ec2fb8c82a33b1c3c8ce53258a9e4dca983c7831fd54bd634784629f3b198c7ce4f398a824d049a88ea91e7145d6764917496f350345bc52db802a48fa915c67724554a86231926d880a0fa2928c4270ada14c291ac66524a1054e9e68152a43b025c0b3520b8ac6508a901c4112be5429675e81a31ef940ce19b86f70e5d1d963b288a1117d3fce33b922c9b7744ac8e64d89840e555a2dfc0d91b1216fa5ccd0851dce12ec83e47e785ea2b8a1d1c5f50cc648d217ac3a3070e0bd21d1c01505ea0da437a8341065e1f643f387371b6e36ec1bd8ac117320e8c459874d170214f4a3a8ba29b771cdc37a850509263fcc1bd8ac08fcf005417a83410fb22edc58887e705860da437a832f1b7636dc7d18ff30fde0bcc25c90cf146f15345ff47e7892a124c63a88a718ad1dbe24387e685eb40cc00a86f506820cbc3ec8dbb213a36dc85282c306e22edc51a8a37047e1dbc63a84951fe63e8c3f78bff0a9a21bc86781d509720bd2852d0331622249449187d915820d04197801528f62bdc29e90cf0a9a2b4a819c0151fd7153c2554f8f8aa64efa124c43d0a92092277ac47d0d0a482a775c24524393036ae4926d26591fee33192a08fb31fec378834b0fb20e3419882c901fe1c54197836d13a248bc3fc881b113a0c94190831f073e0e74932812d019a08242fa83ff1b963bac60683409dd7423c7758173033a3e7a606c91d1819372e07587a2981b29cca4c8c228ff71fec19892db27dd1fee19787d906620b2407f8715186e29cc3fd8ef525263c946188809229a30ac330885b10321a04932839d0bea0a943c386b48ff70cc407f836b25b62b8a3ecc7fb0de21f64164834b0e2a0cbc4e887f92ae127461b69202939b08ec15a838129611fee3ec833101fe30dc3c390a48fb309dc7f58f8f1b961d1c3c4832f06da0d046db922f06620b2407f8715139a27446188ae3181a51543ec88b309961fea6e5cf8f0e8e1e247f58dca9f33125c5554dcb86da48bc19786f106620b2407f873d0e2a0e046e58f991862196c3a588b324ba216c92c83210e5e132c2fa891d188d3e661b6922f065e1bc419882c90e7a1c5494e88b324ba216c92c83212b7a132c62847d98dee0dac164873d0e2a224c7cc935b2066206c44e85070a12081c3ec839d055a1e7a96dc33101fe299461b4feb9fd63e3a917c6f100ce2274901d13f0f2a46a4314874a9fd71bc419882c901fe1c54618832f06da196c3a588b324ba216c18f85cd24ca07a4af58c2a9f1f0cc407f8feb1f1e30dc198959527dd3e3e1988f8f27dd47d62d59390a30f1d148c351758e8645d27c9c7431f25349e3a18d26a31b1204a7f50ab8cbe42aa848c6632121396632d8e5891230144a1c45438f06150a21ec54906fe05941b286d9087a22428bbd16f01120144232446b864e11aa86bc6f929e142f637992f4a16f00ecad250a581fe0cc419783872b2a0d04b008ae29fd703fc1988bc701fe0cc461b901906620cbc07f87151fd540661c390649fd70e1c9208ffd03aa30c43da8c229f4304cc3d14f258592511c94945438ac2150c792875327fe1b4432394ba9e4b158431e86411c2b52ec36e85309c0f15949014dad8a7a2f6a625c4950a7a07d2573c7231e4929862438441088a518c20f962b29dd26262b287250ef52266243854d270616640de95a28fe31584937477b8eee45dc3bd475988f6167a2e8c21b0ba11b2e3338dac8c672fdc3008be889eb18442e744af8aba127c213856929ba1614992443d8c821d6a1acc65b26110d3e3a087250dda14048c6814509e90bfe3c2863281ff0d3c21e82c90e2a0cbc3ac82ff01fe0cc400a8633095e1bd44c486cb187a15841ac46cb8dea4b6a1a7c331002a0bfc07f86830d961fc4a5d86dd0ac247dc31984af065e1bd4164834b0a8a14cc1c5815511323e54249834e9133) (ReplayFast.packedGroup 6 0xbdc149865d0dde0db45298beb186a16a46394beb85260bdc1b6865d0dde52443638b50976714f45e145bd8a9a16f2546c78515192ea65d387e885271c1c3f4829319362e9e3688b598f0a49aa54ac48725ad29ae390937692cf1e1490342938fd21c1c5fd829312ce2eca3b3c3b721210a4e3838b59052628ec63842938e0e29ac1498c530ab61c643b188bf23ae30cc24987e916b2198c38486d50da6056c9cb85270a763a62149cb590e0e29ac54a8ba718e215640ad82930ece42c464742938e0e30cc24a87e90cc60bdc37786d50da6230c45f887323ae4e5c293853b0c4e105c342847d23e6158c1494ba7a8ea2d625b2c0eb02564f5a535ca6b16b31c1c5fd4b438daa1b4c3d94a978fae200a544c6d70da2580c27b47e994a61fa46724a7d86d227c44f9836d083e2e7a529c6d718fd28ee36b8c448fe319dc3b247e98fd20bdc38386d50da21fc464a86590cee28ec629928d11862fec3f2886914a6323c3458a6b152a4afc74185f50bda47740f491af176529ae36a86d32925294e17b86590e0e1b54369921b29262a5251dc2f70e0e1fc464a87e90eba1e24384856314762fec85886150ab2448a51dc5f50bee4ed464747f18fd20bdc3f8853d265a22b48958a3b245a19dc5fa4a3b94761fa48588a530cf619dc6444a538fd20bdc3f8853d265a22b4895922c94771fa43f889eb05ee14f499688ad22563fcc62649eb8e32474244fd5ef2162309a3f8d40d1785136698684d88fd31fc44f5841d0fd21a3c44f82f70e121b54368926b0ace11ec23193a7002a28ec29d8671242928ee99688ad23f2453451d9225171128ee34791dc8fe327ac3f486d70da249ac00a87f11829227e383889f186527ae5e1889f802a227c3f4cbfd0fd22ed45198a3113d30ddc20f47e98e0e326c61a8c9705ee0db494e88b5115a22e43f2914d09fe1e6451d8c73152e1fa4a698bfc8fd3325c3838c9b05ee0db461a80150e12324430a85f70fd126de1c089b58a9a439a3b7c53d16c90bde38482f70ede2d62406c71b22bd1dbe38482f71406281c406876f06d2107c5f3476f85ee1c243688c1f0ede1d745ad476f901a1c2417b8a03140e294c3778c8524ce31f41bb876f17cd203617b8a530e121bbc5d3836d101a3214431c71b23fd203638482f714a62e9c1b68c1f0daa1d7440688ad229a4a4c54488631492310c27f8c5d002a431a431ca070a7a2f9c79c8c5c901b1c2417b8c1f14a61bbc36b874d17ce14f43f88c5c85ef294c38486ef0da20bdc4068a6b166a1c5419789e9184626d45c282c913a20db479287f9113a306c18f886324c926d638482f706ea26dc4d989b493d30bdc384880d166a1b643ae8331055e2e124dac41f177926c61b69005245256e24b3c6d50da608fc3d9480d8e120bdc59a880d181e259c611833118d22e124b3c2f70e122cd4368880d181e26dc4d986910ac21dfc1c085452a0d203638482f7136e26cc4068c2306622e141228bbd271a47ec3388291209d203638482f70e2a09dc4d889b514a61bbc36c880d1fc62e141648967101222ec8a6925d10b622e440c832f00ce49941b695912b720e7c1ce813107fe085c32d827e92cf0db49af480d82aa056c71e8b84869b1bbc36b931485ef1b5c63f880d14a60bdc387915f069a1c2453e82f70eba259a406ca5305ee1c3c38486d906ee469c8af89e913d62f5c20fc6711d910d3617b870f14a60d3438486d90daa1b443468a47101a09141bb95ab06ca51ec0b0815d0d1a55ec8af803517ae107c8de480d94a60bdc1a68709168620345d488c12bd92ea6368868d0ab64c3a5a1c34d0e1242c49d242f7869a0bdc5a1801526412d0e2b382f6901b2e4407f8b428ef31a2ca7442f78e122fac3848b5d065e4e8c3bc8a530e122034630853d002a1b5c36a86d30da20e4c12283770a9a433c17b886e901b283c5068a3e8ef31c243bc932b17551de600a91a514a51aa63548654869b20343bc834d175209dc4b3c3910e12294c38791cd117e1e541c0896706da50345bb496794a61bbc3a6896721b5203652987790e1e0d348e688c110b61bbc38483771f3a457c62c8bd713d627a4747950b047e316c0ae95ac8ef32ea43848a530ef22eac1b6834d0466005413b86ef0dae311c84a880d18c142562a2839121e9311e29d853d228631823bccba90e12283c5068a530ef214f484c477997521c2400a834d18f6294c37786d50da61de464090950a0a311c3428563228e2faa84ac6ef0e12294c5d4834d18f61de464090951166216c0338b5ca13328fc6305095941e28343a68beb0cca0da4764cec9209d3e7636c91a69d1f19f438891b9117e1e5446188690cb617ec2e6874b19eb0e5434d4ba98eba29725a5c6d90dae0ddc0b283650ca614e2530c54d016619c45304a8d8d0652ea3bcc67d21950d36384834d0ef22a3452ec015113f1b4493547e9870243aa3bcc7e9069a1c243bc93cf27451de61a686d10d2200543bc47e9869a294c38486ef0da2227c5ad93a28bff1c445d487e90bfe142c396489f87122d7463d832f002a091463488b118c2055429e9349113a49942e685f519021a1ca778bea869b294c38486ef0e1e29741a68c6922be31645a591e1065e230442d85cd18b642645eb434d8e1e294c38486d719ea19ec8f088bf069a2ddc8af8c4517350d363ca913f0e1e)) (q (ReplayFast.packedGroup 6 0x6c16f861f24c202e423245a98ab2156c60043af875e0a4c053855305ee1c1c36b86d10ab2156c60b8c0b2286109c2578693185217e49f683d326510ebe14980a70aa61c3c17b870714e2578c8e68c2f1182216c2ac855b182e302c21382d109021a142318c2907a617e49f643a38d0a118a1b0c7090b510d0e4348cf48503181c10895c8838f071c2c885932041071e88a8595201d043e1db93e8815b47e498c40a7874622dc08780a7015a22fc8eb8281272d029e1a180a70526043c17b87070dde1b443c681c7116e23043c5885b0d1a4c3c1b083af2b7a2d4a1d7c8c110b656f41d78b46838f1e341a1829305ee1c1c37788b711821e2c42d81c70f6656f464541c784ee22dc460885b118621a44028343021e0a4c17b87070dde4d1c4a6894916c2196433b860114fa2c0c452936f25aa1a6c28681c7055a17fa3c6c78d0f511ece2fc92648f530d0c0538707174228ec5bf478d86ea0d0c3838b4b17be1c1c4fa8665047e55a420f478b8e0e0bdc149810f06861e2c05395e306c11e2e460885b15222a14300884314c651d453d4361975e28845128a3f18d902b617b8293021e16f41a180a70e0e02b45d78a21144a27a45fb40ad821e0d8424a8343014e0a4c38782f70e0e1bbc0568b7f165a21b497088c3118222fc5e9887310b6475c3c581550a4e189c71282d10bf22fc23c5c75d271d02b629d83a3090e198c38486d50da61ecc080841d242a091405693a72bf50e8e1498343014e1c1c3778b1b10da230442d92650686029c383886d1182216c149810f25c22e5c38782f70bf20b445d6436185ee0a4c08785bd0686029c38383a306c22e8458d8b7f28ea4b845cb45bda33a220a1d1d34718da2fdc9709475189d0d861a18293021e0bdc38386ef06c20dd43ae86d924a50d863ae8b5317be4af4197932b096e0e4ca028687056a0e8a1a1c0a70526043c387875d05ee1bbc36b865d226a1ea45d4853b0ec6230c46088bf233a21cc42d87951c4a4a742fa836906c24af428284b706861e2c2dd82f70dde16f22ddc5bb0f191e2e149870f16962f641688bc886870bdc38486ef0da21e2c5bc838f06861a046a085eb16e64e9c2ae90f086c30bdc377934706c216f458943618db256ac36b8361059e05745918939047e56b23d4c65d0e1e17e491188c3118221cc42d8e2527111e364f689ef083d1e2e5ba85bd173916ee2a282ce86872deca3a8b92859f059494f88b0814f0a4c38782f7014e0d0c05382930662043c17b87070da20b3c42d86c716a60ebc5a38505108629f42fc934728da2d821d7d47516590c1e2b184f685a3158c1a642cf91824f1211ac56309f506c6213918c814f0a4c17b87070dde0db405395051dd9029e3ae829306960da40d880a70cca1c2424390650a9a02cc530839121e651e41398583060d06c614993c5118621cc332836d06d20cc417b87090e0e1bbc368853b0362121c0598a611fea51e4a31844504e61ab41db93a703aa17ac2dd85f916c106c614980a7a78a23143e788c110b622fc1b687071336265c8eb869506960a4c087870f0eba0bdc2d282e10dde1b5c36a86d318fe12045ef815b092a57fc0d8852705a20b3c20b841908361e348ad878f0f1620ec1c887ad0f7211c405381091f56390c0b88efc821f0a4c38782f7046a043c1b68342821f0a4c11a82f70cba043c37783af06d21ea45c393c5118621cc2de8b7092eb31fc5c147a98cba220c33b8601118622fc43988690f2a507cae486990d364cb41db81d508de0a9429d8b7128a219c421d43af85260bdc3878343a70e4a7211ac7070526043c5c583311679043e087823506ea1c1c4e589c7083d08d63838bc5021f1b648d382f70dde0a4c45b88bf0f2a4a74a8288c110b6043c118c3770eba1b64609950b02ba05841578665135e26b414982f70dde1b543688687230e0ad45999327065e499401a92e90bea0ebc2f58c10821f0bdc3778293116e22fc3ca929d2a0a230c439865d021e0ddc11f886f0b7a010c4de841e821f0bdc32e8293116e22fc3ca86ef253a541460d88c110b60ddc2d282e10daa1b4c5e0950b047e19940ae8161188a295c087841723d5043e0aa8bc112f225d48eb87390686149c1188235092e126c24e878d0f162ee441d87b90f52043c05384710902158c72281711dfd3116332897b12ee0a4c17b86ef0daa1b443439187056a2c7c993832f24ca00d497485f5075e17ac5df4c1b8da619cc33d867f183625dc4bd8bc1177e295ca85823f0cca55ec0ae933698371b548ee4ba985261c3c17b86ef0cba4e2253ec70f11064f7ca6c48b7a78a0a4a3f4c36d253916a620e8685090e198c231854d274e485229cc5390aee14da149c2f7052619743f486ef0b5222dc46188bf10e61e5494e932d06d216f45d94a33a3c22de245bc5a9146615641498a33244657b44368a7c8f2f14f48988797116d29f65af8b4521622caa2d4ca53146616a45cf829305ee2ea445f8795253a29f45ee4ba985261b5c5d48a83048a22c45a891e12bda21b46328f8f18752ed69da8c64975347bc5a84b4b8abe2d2a519c5a9175228c45198bb5183628fc6394c1b8b522ea45da8a33146230d417b82930cba1bbc29e8c1b0ea20da420f8bfc98372ea42d48bb5052630d43f486d5115a47e43428bf58cca542c8bf8beb82aa105c4a345a99752) (q (ReplayFast.packedGroup 6 0x22dc94e932d06d2029c38380b1162e27e44fb836d083e1a32058c6d705ee0a5c00bc8b310b60b4414986ef24ca0b4400b82931166216c0878843014e2d248588b62802f043c17b865d05a21bbc45a88730b6e0ee4ae4803b052622cc42d8843115a47e440287370162029c170871125d2389439684ad07c6070c0d9862f0ce619d45148c5128ea10742b1847b18de118c29283d302b2056c0ab85dd002e0c5416941b38dde0bdc14988b310b60b4445a88730cba1c4471285b70e5a143428183bb108621a440280b1014e1b5c36885d907a606cc34c830718a106ce149871105a222d440285d907a6176c459885b0dde1cb428182f710e64ba414095c9115a1f3405382e10dae1b4485b80c501a2033c8e08c5109ee13f42a981190365043e17b865d05a21bbc45a88730b6e0eecae488b310b621a440280b1014e0a4c1708bf9059e2fcc388867523961cb434d8699040e143406890b681630a4c05380b1050e0bdc08782d10dae0d845058bd486c3210c44e8795052f17fc8a14287821e1cdc05882d1014e0a4c17b82e10dde1b5c3688b17265a22d445988ad10e6201442d91f92b92210c1678be117aa2fcc24a871125d231ac39682810386140c2b184f707a617642ee862f0cfa0c540f785250fba056c0ab87a4821f02c4053870717fd02c623e93411686194c324866305a2029c14982f70e0e1bbc0878c7513f2197414385b7105a21cc45988a3265a210c29d8015187e121c2f584410ff602c414b8519037a2a52143cb430ca6198c1db848727d1043e087855306c1043e23e8b430ca6198c16882f70dde0a1c32e810f116d0a1e23e84951686194c324866305a2029c14987070daa1b4c00a94ef0d72451c115856318ae14143898843113620fc26a83d308ce0a1c2df410f916a21cc08785b68d9b198c24384210a8210ea346cbb7116e2e8a168c2f705a20a4c05382cf0bf22fca2f9c36d171917ae00a94ee85a31a342f5868b05ee0a4c1688601014e30c42f98c6f116e22b48fc853d002a1b543668bb106da26da366d50b17d646f22f5c68d0bea1c243688681090e17ac9d3854d26651a3617b82930bf2029c6158601191a17d400a8ef48be70a4c17b85f90c02029c2f98d41191917ce36b933902aa029c14982f70c021b442fa85f30bd61a043468a9305a2197436b933f13622ec22f9c709274e4d42291cbb701fe2dba168c70705ee0a4c0538601193217d42fc8c930d0230dc29182d08b771514902452385ee029c38382930c02120464c42d18cca005435942cf814e0b445e38293059e2e0407f8b2e85a30b441a6c0a714b90b461678b7105ee0d3432e868905261bbc36882d1177652ec3c28bc106da56e4459885b2b7a2c7a168c5bb116622b442d85230526155c5dc82d10e2a2c7a2ddc2cf16e20bdc3f4834c8a470b3c5b882f7069a1974377914d23f2056c29186390a4e1b34a6b452382b60db41aa434d814e1c1c368834c859f029c38386d1059e2ffc1a6cb5b17890b3e05386d70da20d341678b5b075f3f8c14982f70da2295c58f95df16b22f02167c53b178e0b3c58b434daa160d3405383af02aa0d340538bc705ee1dbc0538bc70dae1b4450e85530aae2f542f98778875f05945f0434d85ee0ebc1a68523273a154c99688ad23f216ec50e4523875e1a2405386d10a46159400a87768a470e241a683af0d120a4c17b86d50f524cb452c8b21115a577c8fc8bf5179d0d361d7829305ee0d341c4835f0a451ea614987130a0a1a2405382f70dde1b4499688b310b64c3c03394d90aa62ca400a92068a47296c591832f2bbe2f6c99688b310b63e5417f8bc8869b0ebc344829305ee1b449ce8553265a22cc98790cd06990ebe1d7835f17750ebe344829305ee1b5c36a83af0712295c58f95df17824cb4456866522fe542c8fc841702aa149429184970aa64efc5dc43afa73a154c99688ad23f20ebc2ddc15526d90ebe29084972bee2ee21a6c5651791029e52980a684631c3c3d440a7852608c438785bb129a4734460885b05ee578c053855b0ab2154c384834d1872268c5e442318b762534053855904620a4c17b87090dde1ecc1d745bb8526029c2ad85590aa60bdc38386ef0b762d4c61e85f31272319a4a6c0a70ab615642a9829305ee1bbc36b86d1148a29d43bc893914fd16ee36a86d3129a16ec33d9493014e156c2ac8553179217cc5ec494d8526029c2ac86d50da6524c4a4cb7506622c8a2ddc29305ee197411880a70ab21c3c37786d706ea46e446188c1117e21cc42d8795265a467471285f5129216ec6d649498d0e0ad42408856927317e43c648b78a7a4cb23d9c65d04ee154c38791cd1186230445f887310b61e54996919d1c4a17e45ec89a318c50ebe053855305261c3c17b87070dde1b5c3688c670ab647342fc83af18791ea6a3394d88f1b5554932478ba38e541494e45ff8a764cb21d7c78b27d908c614980a70e1e0bdc1d785ff14a61e341b687a92bc64734460885b0ab208c23d4c55914d11e3652985ff05ee0ebc32e8293014e1c3c377929d116622b442d912b239a29a42aa8a6705a2478c536423184622e0a2ffca53014e154c149870f05ee1bbc36b86d10b5217cc2ff85f927da47843c5c3d3118213dc42d93128bff156460845f38d261c2436b86d1148e53741f393b50a2e14642f98a890442) (ReplayFast.packedGroup 6 0x32c465b84bb193d07ae0f58b4b04fe07ac4a68c610c8a18fc35a961d0292311c2d585ad1606308a13fc94d18c2191431f81510be60544322863f04fd17ceb0e86b483d7253463086450c7e385c0f5815104ff58742c886b683d709fc9f181ea84ff253463082291b2e09fc6e48399175909fe6308e051c2e37a4326863f04520894137836918c209fc0c48d0284ff55fc19384bb188a30da0f5cc611bd238141fb803d129a1a542d685b103fe35f4026957f10be17cc1b481eb067e4fec17082fd1a0635a409b84bb1b12273c05e808883d701341fb803d18c20c9c2d585ad025205340a48d551a0612ec6118c2b167e30dc63281eb04fe2a522f9c5ad0b6207fc6308d7d10be193431f8dc92ad229ec0a48d03097630dc54985f294f729ec19f485f8c8a19342d6805110be283a53dc63f0c9a55a43228089057a215c5d4826c94b72e3459f87d91869283e4ab8a1b03da23d24a6d57f18c225343c48e16929b296cabf8e0305fa010c2d68c81129a29ec6e6836d141e17dc50d8a9316f129ee2d585ad14f532062d585ad191a32042fc848894b7321431f86d52afa1e2452d4c8594b61e241c2834098fb548c6744c67951e355252dcc610b56385c6f58d6b0b6a296c6404a7594ea3642549c64d0dd22a4a632cc2b03da2cfa630c5ad045a16ac9f1861a98bb2cbc5e38bfd01fe2e0262dc41318ad3166322863f0d6a1ae46f98939845a24e262bc22b09a9313e19b9156989b00fc05581132389177e322864b0dd218fc56089250bbd31162d585ad002a308c6158c35188a4a72623d5251a09311697892e88bc71c442f14c3f8c9a18fc1374c39831209ba60dcd07198a068c6924bf5844207f25f9c6e70c9a1ba431f85b10b5e09bc0c480ab02ee4faa5f5c21d224d2fa60bf830e975f084410a8d5a975b35545d5c6450c7e1ad42cb86b69753010c326863f04e207840708088974f010c1119244972f16b42d784e907d12d9e6ac85b51ae92d2631f864516912d86322864b0dd218fc2ef4b438bea18fc3228b430d692d2635a85ab16912d6e2049520969716ac5a18b49802a308a507c5ab141e2834322864b0dd218fc1b685df17552d0e2d68015160730ac2fc8c34952b4a2c94e4a938b860d92547d5371a7529f6326863f04de0ad415d912694f7546c6434a638b6216bc5314a7599de12ec6c54a6d8b5616b430a89b794ba26da533cd6b1b720bac6824a63a32e4882530d5131aa929762d68e1714b618042fb8c9094b716ac2d6960b1909294e34b8d98949f177c1c84a3bab1635146a183951a7d28a66dc83971aad27e61bb830a93ef005461849e9801650ea4dbc5ab190216b464684890bf255fc3c491f4936303e4ac349af8bf2385a4d1c4e908c525d62098618929b0054a8a493988221352498c40d0121228e6dd889a8e9f0db43a7488f8da21b5c3b747e98fd2015c028895b08f61192446ceb91ef2068c80e48538de22fa241fc68500ae014420e9216905b17dc5bc47fb8d121c8c52347f780de01cc28d47e980de01cc2b1851a88931a1432084490d651f36202957886871ecc378865b0cee1c3c50294b50686230a3d9c65b238e56e23d4c0432bcd1e9638d92868edf014c02b8500888b150423d84448ecf14b463f47618a8a369220cc4190a4d1c1e26684d11ef91b4e0789232862f015c18b46bf8ca6190ca26468d8cde1d6a245c67d091512b633f84ac8ce719bc1be823f27b61d6a2ffc5612b6d17b68f091c9111917ae20183e8885b005c3a1864b085a2a3a2eec4930bb71c64362452d8dba14b43bb45d18e3e3c92292c495262d13562d685ab0c3512b63b084ad0d86506a256d1b90d7e1d8224ec65b0e95122e94981ed250609f2220c01706220c34112935487c73d640d18ea687770dc484e43b9812a00d21d7c7431fcd0d8682e944929061d2a1a6c017008601041874307802e0bde03c8043008201dcaf842d38e461a2457385d10bd9070e19781c285a30a949bc41c38cb218040e142cf81fe2942149c293168d0a5e5b380ff175d0a4e07f8b96814f01346c44017802e0d34053428786da48ba140d3090ff2206c0d9c71505920cbc0d94239913a1e543f441b39f8e5642053c239002e1b5c36880a724d61e1463f8c12814f0a4c17b81b30cba029c1b695b91166216c37795bd04721b5c63f8b32814f08e405386d712e908e611c80a70daa1b4c1408a4f29262dc2140c15b05ee06cc32e801705261bbc36a86d30d1e0db4adc9309115a0b248a6912f045e2c7c20e86710ca908e60538239281a2dc211cc2f703661974149815b1361070e155867928d506ce36b8c7f0e0e305c38386d1002e029c5c5873d138a272414982f70b4a0b84377926b0f0a2cf46178715065e0b24ade810f8f6a227444d913f11261fdc447849b093a0c7c11c82371c964f72053c0171fc60ddc05395ab021e237c0d9410f814e0bdc1498017021e0ddcad595df126206ca087c017021e26f44dd80a706ee06ce20f83ae821f2e9c00b40a7802e1b445ac82f70e0e30bc32c87092706005c7f18a7105261bbc741888b10b656f459e4017814e005c5e382f70e0e30dc32e82d10dde02cc1c081b3116a21cc08785b70ece30c20d9c38113a6273c94e836d083e2e32087c87310d2572424581d51ffa29ca058c6652419005e05380170e0e214a00bc2f7002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc228879d07f637824d1c5630c8a192c2c989a2949f1b6c06880cd1bc2352422984510b2648224d7c9af017a03240618cb127ca33524d7cd75041237446ba804d007216ac2d689af0d631e741f586b0935f193409b8de32b320e2c458834092ab574caac49518b5616b434a86970c2a37a2401c1432c391e46104820d1b1626bc6f446b1929a574c6f446058c8a192c374863f0c0a335402880d9051e02ec97980191a5e06ac6f38567149d18160d181af1a92379c2c18dea867b0134106879c83af181413b81d714e6374400d802316c20e2a0ebca6d0d6235840e0820b14ba0cf454b81d68d63181413b820b009a088c12c956319620b8419e88031bd600dc07182bf0d5a1ac46f095590196185a302cdeb0c0a04e409e8d490b2a378a302c9550c0a2544105804d161e096465880370f3a1e443d587b703de00340524b0f809a3584aad81c125bd1816302831916071b4c68a49518b5616b41f58deb12a22c0c68a8de92ab22c1e1f98ddf089a11446f381af19a9181619387dd0c0a0c6468a8cf71ac20bac09a954d009a25546f58d89160716ac2d683eb129a25446f4494d87d629ec1f98801972e377a3eec6e90daa095c18695628c0b33dc09a954d041607a40268d6103820bac0f787dd0f6e1f4c400894d067a25544d787910c0a37a252ec2e12ac635841758a5c94db26bc6f4872b147b378c2ca8dea935f16ac2d6956f1bd5255610589551ac207044d78d8b147a29b46a487b70ffa07bc68a832914e603c407c8cf71a5e51143df87d727b929ce18c934f1a2929b651e8d490fa225546b081c127ba50dc52ec2e719ee05fc6df4a3d872e031c6df825d1961283e14793e492ab25546c589af819a03241ca8d491962255e0c18dbe92ab095c12c8dbf19620e5c0658d491bd6165c6f0495184561ab430c48f58736362a3fec20b063207ba35ac63f0daa55f22dbc0c1019a333229bc5f90bee12221d0ca5d033a067c661438d80a20154151429d8d3646fc24e41eb83d618fc36a853707420e346f98dcd053a061c3a9429d83d60a7429b83a1071a37346f985ab16ba1ba436a8b6f0d6a17d46dc929d116a21ccae481d517d2584a1d0c537053a254c4ab863f0daa0da43aa87fd16dd0e3629b8dcd053a28f429b829d0b5a2d8c2d58b5d071a26bc5b6438d8a6e29b435785f50b560a745ae86f90cba095c4db82a512a225540f58ddd1b7235ac6bf929d1bfe08440e088b5117221cc3cc85b707420fd409c80cf0f3e1f840f7827706f60e3229bc5ad053a2d8c2d58b5d141e17d453983692afe2dbc32e929d116a21a429b82a50d5a23d45b44a9999e20e6c67745378c9a18fc2d5829d16ba55fc5b78a0f0bea29cc1b4929d116a21ccae481d504de07ac32586e70306063c05981772a2214dc58b8b3e94e7283c14e8a73147a17d42d68b630b562d7437c8c0d03aa0d3415286ad16d219d48e04a73853a254c4ab863f0daa14ec3ad8b6f15262c741b6838f1b79283e2d6829d16c616ac5ae8a0f0bf22db2507c29d141e28f6abf8b6e941f0a742d58b5d0cba1be45078369253a22d443995c90b6e075451e85ab16ba07ac37486d52a2e44a45574a3d876e192c31f818d0312110c5974a0f853a254c4ab8dc90ffb0db45498b1c869b193431f826c853b1ff414e89b7069a095c0f586e90daa36e46bf961306320c3c3698d22936f16b42d8821d03fd24966118d428ffb1ff400a8a73124a1e2415a829d941e26dc14e8a3d071d1f9e3f38b0e936f24942fa86b5136e1e2252ecd090352331a4dbcb4316911ad6322863f0d6a26da52ac0410b6216bc04b80f300690a76322864d053a177c6ed4a0f941e28f61bd834c941f1ff41a681eb071a368c1948a3c924b0d341c281eb2c26368c97d834c8bbf16b42d8822103fd0d361a68dbd03d6367c2ef838f124a4a5c549492583d624946cf85df12462a4a492c6e91b3e16b436a8a0e8bbf014c02a8bac869b07ac2d5834d0bbe008c03792a5124a045c67945df869a55fc2ef8a3516220dac5498bb68bbf0dc42ef48f58cea1a6a1a6c5ad0daa07ac374830b22c21ff4322864d0b560d34039805111ea0a7cabf82b5247a28ac3c48a5c869b07ac37486d5061a0d343fe864d0c7e2c0c1b28a9906da313452a8271294e02845c6828f002a377254cc7fd160655fc0f586e9069a1b54a5391c50b5a0c2c8b0830d0ffa193431f8a9901560284138828f0da6368c6b983191a252c0e2d686d503d61ba41859161061a0d34322864d0c7e03cc8e28097160e2c0c1a581750eb60e3c1518a98960707ac374834d0daa0c3407991c50b5a0c2c8b08b029847546469e4b0783d61ba41a686d5061a03cc8e285ad061645841b68b03812e191432685c314aa0e3c1514a0f86160c348b086d317591ff62d685b104ee080c507838d1ae607b43fe8b031b7a0db4abf8c92960716b42d882770406283c1c68d7303da07ac6d18329160e2c0c1c28c92960716b42d882770406283c1c68d730b5607b463d94990ff9283e3748f710b5a16c413b8203160609dc2d68a0f03da28642e14bad9a220c646b847fd96f207b452a45238a4630da38fc71f0cfa1ff25d4cb4b1a9507ae0f594652a412d2e69e85d71aa92c0e1c98d7294f70fe41ff8de2929b3584acb8d7490bf16b42d895028be7377c2da8d628bbf248c1b685de84ff) (ReplayFast.packedGroup 6 0x4f0a145c05301f20a2a19ec5971c2100462028b96800b00446a4800519ee0cf45814011802237940028cf70c961b9c32686e90c7e05f40b4817f0a72110c6978dbf0d6a0d943028deb0b06379c28e836d16e918165ef815b16fd00460028cf7030235240ba8d2f034200446f345eb8db61b9c029805709f90ee6028937e867b001467b819d034634bc0828cd483af03c48e2410580a22952003c5ad0b5e17aa002c007000900462ba8dea800f18146d38105042a08446c587dd1ac1001630c8de10c0a369c09a80051a2a03ac0088cb103ae04243df80070fae1e420ebc6051b4e0bac1748d6104c636fa008c0051a2a03ac02586191bc218146d381350196001c08482e105d63584a9395592271001e075804b1bc218146d38135007216b42d787b90f7e1f1430b83eb2ab20fbc6ef83e9098e047c18c85df1ae9001630c8de10c0a369c09a80390d62001c3df81d7000a3354024879d0fa600446b082eb2ae50a2e2d885af007e0ee2008c6191bc2075c01c86b10c0a369c09a800519aa01243ce87ab000e1efc02985b10b5e010c00882e1021203a407680351a5e025413a8cb08023181408287dd1b1601246d38135007216ac18995271aea54746f440058c3237840eb80070f7e1ac402986051b4e04d401c85ab0516362c0028d61008626c469780ed02120b8417483132a4e36fc6ba8de904c60cf465887ab12a9001600387bf0c3237840eb86b10c0a369c09a803905d60424002801124950a2e02986051b4e04d408287dd1ac20baca2281091a5e03a44d880770241075e3028da7026a02f406880c50196033c6c58cd5196235240eb80931aea0a2c05d40078c3237843eb80070f23034406287911b1633546ba8801843a0a2c89340078c32378435886051b4e04d401c86450c7e185c027804d0092377c6ba8cd5000e021c2028407224e378c6f4828b0e56362c35b86970911001e01c86191bc21ac43028da7026a185c0278ddf000e001400187d70f5e04142d685af07d22e5c2638de3246e12e46f29437014a358465887dd030a063c51d46b187d60fec1f788011bc5186630281050dd21b5430c8381061918663028da71006352447a86b11a5e03b43028da7026a186408487bf0fae04143ee8d610b5a16c46e8887527ba35d230cc6b11a5e18146d38619026a041401c86db0dce1ba437085ab0daa0bac1748d611b7e010c3ee9527254a0c4c1318d8b1bd235d465880c9009a55943d687a128b225346ef845125751ac630281050dd21b5449c86b1061e2544a0946b18d62352449c8605020a193431f87dd02da09c24a8c6b1135d24e6358816b1a911ac635880c7018232c466a803f00a2114c4d88de7034a3452358c6051b4e04d401c85ad0b620e5c1cd8dbf1ba2362c12b817710ea35846588d7505d607043d880a68c3316ac2d68205043208546f48d8b0d5e104430c46059bd618146c589391a92033409989510d6200e42d691630b22162c6f48de31bca085c53d84b91b960f843d18d15098e03a40a1812292731ac4401c5971bd5181640186050f7624e4658803f012a09640bb8d611b7e0bbc0b58d490266042407480eb238a014c68a49398c0a1eac51e89392b8e335249cca3d1272200c30289a3149e3524099954e949f1ba436a814d22ce486251ec9390d6218143dd86db0dce017c06380bf0212352466a80e901d605342298d150246164c22884f69273200c1708e031ac20bbc6df8939018e26be0b68d4892730b8435886050f5602940468cd508a6379c49c921892af0a3c97949398286053468a81a51a91200e49c88031a92181469780ed0d621eec08481370b26378a4aac0c92ac924e64018d4905c2380c6b082ef1b7e1ac469786050f76061c6f2859313ae378a401cd2f100632c430287ab2acd200e697893910052546026885f1ae924e649c895701da18143dd810905c20bbc7018d609273053435880e1007e18143e981370256378c68a840f22f21aac6ba822512723582401cd491a5e26bc6a48d2f0d62114c0d08de68d63200c6c5885f1aea00e402686050fa61e4410489551a9204cc6f086b112a2491a4d7c19f19a9255630287d310be35d43c887bb0f5602a4658816b1a5e06146f289d71479200e30287d310be35d43c887ab12aa335440195c71961200e4aa8cd5100605dc6978183033e3522401c2591ac2217c6ba86050fa6200a4aac6050fa6217c6ba87910f7601444d18d6112aa352409989af007e024c8e280e904ba36fc1778108935f217c6ba86050fa61e444d189551a921eac9cd8cb09347014430287ab0086380c12c82e11962553cab2812b1a5e26c468a49558c0a1f4c42f8d751ac224e44018cb10c0a1f4c42f8d750f221eac0b695651a5d24e60c18803a88236fa3c8cde101a2032c0678d8b196235240c182591b7e51046b046b187d6200a302c85f1aea1ac468a812b0f2200e402689390f3a181465880c9018e362c9318d488c0b00fc6ba86b11a2a04ac3c88039009a24e43ce81050dce1ba46e886051b1603340618d4919aa0144049816b2ab924e668a83eb100624e45838de8900716ac2d689548d631ac44018d8a8d63050c3268645054a26bc14f8125149e35d4104804d007216ac2d689a31a9204cc35849a38286193432282a5135e0a7c0928a4f1aea082402680390db6158c4d18de32412)) (q (ReplayFast.packedGroup 6 0x33041958259199a164cab0432b800a0ee40c28cdd097e060c668803f0dd216c42d786d522ca17cc66441f3846a00fc00286e70dd216c42d786d5065609641e1846b020616dc0c1916503e6336c6608cd1199212ec2f9c2ef121a02ac01a41f38dd208d419583c308d616dc0c181850daa16ac12c9165000a03141e086af03e6381467e8d651b8638042da82ef2a590f060d48d3083e708d42d58259000a54bc00386af078233fc67595411a0612dc0f943c1800a0edc2d584bb078237d46e08d630be6557a1e0c0eb078116de030856987423492235c5ab04b200141db86d500c21ba40b581771a9e33a469d8cc71a8a0c4425d840385de031456c8d4d0d5e319a1e1c23500c202f437386e90772040c0b589ae865701841958d3f1a9e33a406180d101d6331c6a684511a960f0626883c0865708d437386e902d6040c1dc832b0806336c26883c28807131c06280c31b1e364400384d11b190f0e6668cd707865582195c0630656030c66080eb0782336a1dcc03f0b6216bc1dc43c180c6001425d9236865700141db8d9119de29d413fc0eb246d08d613f80c9017e032c0308005076e192c31f85ad046a0f041958593000e16142bc8d09198e34fc6a58d530d5e20042698ba908862f32195c0cb00c20caa1e0c32b0db61b9c2c98579198e1144280432b9a9a16546ff42358db61b9c11a827f019202fc03080050656100c2b485b708d634242c0858d0c320f0468e45b78b5a353c66d8d910b021abc40086191af22f322b4c005076e192c31f84430b1a162c6ab446b819202fc03085ad08d6331c69f8d4b0d5e20042688ba9179911ae00285810b2e163430c83c11c21100e195827f0196018400283b70c8a192c31f843f1a9a34646f68df709a2100c2bb8462880737dc0028df9078312dc5dc432b84fe02fc06580050b5a16bc00396271a3233646fb8dfd08ba37ec26781ab1a62041467d84bb2a6109fe0308ca5065632cc1e08cb5018a09fc64e43c18b260f0a13fc32b19660f040308ca504fe165465f427f800a0edc65d8ca10db61b9c2d685af196e13ec2679627197a06ac651810504fe54c21e0c061194a16041e043c3aa5e001a1e0c45d196a031464e432b99421b6c37383d307820f0c2a985010aa6327c0308ca5000a1b6c322864b0dce0cac2ca85890eee14c465c81eb097e16a2195c4d3000a0e9c02f8063076e09fc65b850f065621421e1c3c1000a0e9c6508061194a017c1db8cbb0afa09fc65b84d10c190f066508061194a0f0426984d1078632ea1e0c005074e32841e08cb5018a32740828ca3080606ac65d440380c2329402f8005030232e435383c38afa32da1e0c061194a0f0464e816911ea328a1e0c061194a32840828ca30356200a030c0c701820184aa98c9d0782328422981a519750f0606380610b6e554c3578cbd018232744008ca908a232cc2eb83c300a226c41e043c3800a16ac2d6804313f616d465343c1818e01846518061018e030464e955308a6068465d4061819e01842db8a53017a283c6ea40618786100c322864b08da15e401f83c30b6e16ac12c80c11992100c030805319ae00143578ce10b6a018c05e86e90daa336c23f83c11996087442f8089199e04fc2358cc0878300141d385b5288620c43e987db2b2e0f0417084bb23363302030c0c119ae11fc0608cc3000a16dc3578ce10b6a16ac2d6806119b654bc2688c410bae26dc66540618182330c00285b50b6e018405e85ab0b5a26dc66594430bae20dc4fe87e12096509c6674403800a16dc35780c10786338412c8cc90b6a1b6c3738007080611342b4882b0b0a13ea415c0c10b6e0f0c00286af19c2096466485b5000e100c2268569172e336c6708005105612ec0c58cc0905716ac2d68481272230722b4ccdf000a16ac66e856910560a2c5cb8cc519b6147425b8c0e9057337c0d28cc2878711442db8b0102f2001402894810dce114c145803f0126471407488010d5e16ac12c80c10db616b42808b4310560f0c6738d0119d633b467c85b50bae134c620482b9a3a069470543c380be018c00284bf02161ee43df882f10560f0c00283b70be6510c5b34b439a4206945a14b018b6e024c2298b01017a06846968b49851e02ea580c5b7017a2c02357c4110d5d2c0605d828f1bb116de06685b71602033c6c78b49034a114c6ca4b499a1a0a2c2298d29034236525a1cce108a6384a4f4c7ab0f7627a40524b3f818e573c58ed3cd2ac92c461f78616961f0fcc30b4b099ada0964940495781b2255a4aac0ed0f45001600289550b5616bc2a683ce960f131c26894231a312c0e2d585ad0c0217ec4fe41d780a6075a42ac3fb08e621542874955800a2d6c4aa4b01819a031c6554afb827604b468d4a9789a20f8253dc04f009a35da3c8c7911be129ce2b381ea94db4d6c3c44a5d827236aa52ac205224e4a02529c0cf2b09293e325864508cd25564aa8004947b3814ac68df49383363c1cd8da8934716b457d89a30a6e180458049af92ae351a4d1c5ad16122bea4aac64b0b5616bc98f83ce92a319142d5863f0b5a185462b86b8929b1ebc05249398256372a47ac1ad1007160465d46af8b5616b435747dd87e22702357c6af24791e4670084d11a391ad632e86f923c51ac670b8a531bfd186668f8619099a133c68b46199bde134c68d45398282) (q (ReplayFast.packedGroup 6 0x1a7448d833111f11a76152838309ea56ac2b491568a8f28b473d8665054a55a4ad5823f123e313c4b744f585460e1c516866506d20e0c151803f00861c3c256896f047e0dd4137891f239a0a9419b912c895b1c3c1b4838305464e2c1628381123d0f061c182a312da17cc47f870f0de60cdc451872e87070f04ad582a3050223bc1c283c085ef0a0403a807907060bda1e0c2810782239c15188ef095a1e1c8e188d6895b0a0415188ef06fe0a0446e84f511d50f06140807500f21a5415f82a311de0e1c73d42a385461a5425686cd095a107415184ad0a8e19dc3c58369093a22d4434865b078219c401f8045087e11bc34e478b8ce2196c01f8043008a074477882a5088610fc29d846f0a26515a1e0c4ad0a8e0a8c33b8281008a234c3c588e5269a23ac465870f07811e2e14084ad0a8e0a8c3c588ea8a8f1bbc37d86f90a8e26ca366c28100ea00fc02180790ce208fc15f826e895b25dc49586cd095a0a8c33b8041007e499c3e383690a7614f44c1816503311b3637886fb137d12b614088d712b20a8c32d836d06990bde15f8e7a85470a8c17b912512ed11161c095aa869b08cc25642f7854626ea172c65f08890a8e15182f70df60a0446789450e1e473446088bf10b61e5417288b712560d3449b44f58502234c40e88ca868b199487642a38502239c33f8075008a01e4244870f131e0afc9a891fb13da0a8c4b442f785020bdc37d807500f20afc25a88f512d10bde17b8281008a0d1436688d6888b010c02284f4868b0bdc1a286fb096a1114481882b12b10d168f7871b00ee011403c82e1068a21749a88992912f07b43d2485d9182216c37d8041008a0cb439885030a8a38c217bc2f710ba0a0444b880d11c6244433f83712b6a0a9447ac37b1cf5225e38d86fb11fe258c16190c485ef1c6c37d801710ba20ac4b190c505820bda42ec6fb09691e9e16187d28a8f010c02286690ba512d638d921e8843012c49c434d807e011421085472b250c1e32f85ce85cb010c022893b127e197c2e7946f0bea0c1c3974281a51223d41408671131d0a0694488f505021d741a687470f1208ec44b885d0de21c3c39c803f008609bcab482a506d20b943d3929d11721e643f0893e85cb01dc0208043008a01e42e7934d0bea0d2448b83371df21cbc6db90b320560b9425a48f584760a041a6885d0de21c3c33b865b11ea55a41b4931091eb0a041a6885d0de219c4335878b130d225e42e834d0502010c022928913760d0c2fa860120e626ca35ec6770cb61af242ec34d137e1bec01f804304764a24244865b10ba1d2c4c9836929f921769448489050222b4895944b128920c638794c4869b0d344184837870656aa418c281007e010c0228a2d133208ec944867104de28841528831123e4d34a518a0890630a04944803f04762664338804304de288433b82a529fa0da4ada894a90570ddcad5480380964b4a3f0c32f07391f4e2d2925a8f4f4a244ff476b835a06a479747679d0a06ac729473585920db43788ae48dff3f041778fde8ad30c1c48d832912890c1e197833711f10a0618382810ad11b2e00a89ce8adb0cdc7184281860e0a0439a801b00321b2c2b681668d9726fc365801b0032059c21386ff00ee01ec2dd851a8dff24bc4ae80770036048437f89a70f0631fc4e384910de22aaa39ac3070502005436546ff8e4a5022365c691003600643b3816685030c1c14086cb12ba24bc03b801b258a048c4d3811d1d3a53544d646cb8d9625b44a292c513be1c8437f8a2d0df6312c4f8876b13251bfe1e18543140627c437f8a6a8d9701dc03d92c50a361cd407f86ca8e6b01dc00d812300820114493895f0a0a04747628f63097e3dbc2a689588d9701040228927126614147db91031e0612fc882854502b624da140c307002a0a022f9c965078625ba2dbc93b0786252a140c95d137e24bc16487830f0a271c4dd836d0de2274432d8280860f0c1c2db892f00ee01e44df832f068e0e2400d81211e960474a1089a6896b226c25a87a68b6f0dec1838015112d0c1e4e7895314620c1c17a456992a6273c51880ff12e50c1e5188953060e1f6416a897288d74bc439a4445807e011422244038cb647921e1c7050d950d361c3834c87830b141b79448869b08ec3379568854714f41b691b923624ea211ac05500a2194c32382a283e7100473c41dba86e50a4a22405f80c2001437386e90b561b5411a805f1a1206140be816b0306347467381031a2212fc1dc8cc30186076c6868d2104b2342c8b285b52abd076e02f80c5018634643578d0c817b0cc4559405f846a018405e805f02fa076c0f98d4d018a331c5078d4686572b1c29e8ac283e7018411a805f02fa076c0b88d25074216ac12c8005076e05f43578c670dd205c4326818906ca351431f86d503161d6c2d68801077211445d4811316f22be41b78c7883b708d402f806102fa19340c485ab0b5a34fc06180d1198e35341dc84510226352c1a695450626549c492885d16962c9a02fc23500c2017c031800503e605ac0bb817919d2354407584bf02161ee4417832b1a7e030c0688cc71a9a11442298d4b03b6354a195c0611a8a33a411a8005076e1ba42d586d504b20f0c69d83110806331a0f9c23500c21b9c3748103077215a437386e9020607cc11a832b018a164c1e0432b8772) (ReplayFast.packedGroup 6 0x1d3436188aa8dcb0ddc37249038ab604748f48902921354a46c2490781ea5842481c55b22b1131624a84c483af0dc41b68ab0803300640eb48ff803226c22e1c0190b8523e600c8a9291eb00645f948f38032298a2ffc0190bfd10b600c842c862f006418b48ef80324d0a475c019147d107e00c841e8493006412448e7803245da472c019120d238e00c95b687cb00641f243c580320f12253c019094d237600c950691af0064a3d46ab80321aaa469c01924e9233e00c8ea885b3006416c48cb8032412a45bc019232d1f2e00c87ca91470064a8748878032474a294c0190a51028600c80a0876700641d94871803221c2442c01923cd108e00c842290fb00648e2485d803245e2423c01922dd00d600c803481130064044483782622a5a418c68317dd1b9600c8a930bc9199e9f3866711350b6e00c86e505ba0b6c11f89068dc71b9c36e86e30dae50723ffc7ff064516de02785b68a4b1cec29247dd818e27a2053c04f0fb900ee01d80a690571c54ac848218e8a3baa3f1c55726c11f7e37888468f8f1bcc418400f8256003a250c0ed2aed010e16a8042893703645a44419893610621dac4a107691ed600b93528bcb005c2f2430b802e0c2a188c01706210c3600b830c8e17005c3854793802e435a3c5c01721791de600b962e8e131a4c3f146cd898e514a365d52122f91b2639387788d7f005c894469d802e4592178c2c505e1197e32f905e8ccf1bdc7d1464f8de61ed230fc7090d91186e6ce90708c271c3ca5a448f8de656f2246c64b0c9d006e246848e801f03ac084400390721eb40528003001e006a2f9c0172b5116de0678b108ad31e5489f82c5293e18a41a845478e320d82272cf7903523ae2256c727148d10de1bf8436891718f4320846688fb12fc075812b28b911163338860878704ec09c873086a711ec966846527ea518a1a2cef5254608ac23e8685083a118c8a3840709a90c3e07c963883b707040ed430788c2116c32a42e5802e0c3a151c4e526b90a06309919e84fb006490141f1809a1e4c0f841fd8b6a12ec56c41e787ea00f406781390f39072e1d384bf077901ee19b811080f3020403f861c80ef1bc437d8c1480eb1bc437e91da808b216c92e8715065a4f9c18f85f50fbd010e00b89f8808340041cd90a8807f050491c401f83a209c40e581e6803b1bec29e92d9128d006e01e83f525fd0066222827d0032268413e801d050223cc1518a350036289ca2a88ad229a56ec366897280330a0400c88eb003e0aac01f4019803a00fc00f82a505460a0403b807905560cdc1a488ef06e2515445688b9229a1e6447a88d3058a0a0403a801901760e7c1a981a1033e159c74f403f803e0a9400d803f00860744020801d00360a8c51086fd0502239c01f80432756221432b853b04de1afc4c7404186f625a200fc2a3003e0a0403a868f003202ec2b38f211331007e00e828100ea01e400d82bf04fa01dc1a4801f09120cdc82d80151375007e00e83710502515445c8799003e2e94475401f803a15a4947401d84fa248c2b3801f003a455200fc27d002a242200ec01b122e0a04465827d1246007403c807b0e4607f4489891b0c3a412447c401b80364494481401b854609f4140807700ea01e403d8349003623cc51a8a31066e0dc402085f5003e01149214041854609f451a837114620cdc37e8307141a0b940204307854609f451a8371066e0a044798045a53a22b4332914d2b7625cc18382a51529010613e82a3146228d4020804514321c444e7872f002a22748598ef90f2a12fc3a64307807e010c94d401f80860114183401b8086011400f830700f201dc1a4801b003e0d14509801d050207f44758a0310fa25121a2c281003a01e439181fb24f5007e03c807706920d1400d85f50786007c50143c3850223ac1728a1321de251200fc281003623ac1b88665253a22b48a695bb21da25b200dc07900f6006c2d9801f0c360e0e3c294bc803f006c19b8043008a1e1493c401b8086011400d830700361a0c3c294ef130d006e19b807900f61e1417f801b297a186a00dc0411df2011485980770036007c03d82e50a360fa486484bb024642ec4d34345854628b419b828111de19941a2896f0f0a0e0c81e82a522ad0e0e1518a2d050223bc1a2896f2b7620243c285f5070648fc4f1438390b61bdc19b8f5685ef08cc24542a384fa3fac3c186ca84fb12b417b82a304fa20dc2a3427d850201d403c827d057e12b402191ce85470bdc140807500f209f415f84ad07060a8c02195e30786473c2f943c387060bdcaf182a3066216da17bc07904fa01ec25683c30c3e0e0c2448a030d3a284c17b91cd0e324ed44ef42f7895a0a0403a807904fa0afc02182f7239e25b217bc27d070612b445f913f2b760bdc48d469d8cb219fc90d888723c1151e38784ad078609f41c18041007e27fc4b489170b4a1bcc16283c1239a0da445f913f235626ec0aa95ff033215244f644ad854609f451083830556151c34e82a3145a01dc03c8e7b095a25bc1ba891f06920cdc82d469d84fa0a0403a8079057d151e13e875d0f1113d600b882087830b149c5427d870619fc15184f50a8e1984ad5869d1cf655a4152822f047e25b42f988ff07821c3c2fa85f9066e47345bc88c311821f9442d827d03d2292c4af8f9512b91a7627a8e7b2b56)))) (q (q (ReplayFast.packedGroup 6 0x12ca2f8e2a981b1a546068723188a30aa625d4c30a353116209861d1883020c28d4c2b981a161c2bd87230b2a16443ae83810326052c8cd851b19c6102c02e8c231622134a611c015272130362ca85870e8230325f7cbef17e530760a8960d2c6530361c0890703252fce86193c90a352c3e25288888c37186c8514af9961e2c4434b8af9034a06747cb4bef85120a3c0838ae4964f2c9c806493f845624fa531d51f149d26be53189ae97c718fc326827295172a2c84d839920b109c631f864d04e1289e320936489a7407c719901109a6402231ec63d270127c630085fb17c509964f88a2684a309441324123828a048a5f4cf8b1d0e06b480f4bb785d600ea5d6d0092b623e2a16fc2df2bb6059a5d4c691053d119e442846684a7099c1294a438c82290a5b1cb631ff12e961fc83f321f52d8e5b1909e8dff1bfc7658ecf05ce3b425cbc19304ba0652416cb69249e0db44164b8d8cb6538c5104b6999063ba463c495582662552510c6fd093900ae0158a2089a7134c7984b5b807200f401b8e2082a727c40a94b01ac4a50f45804a199f8a0e6c50c4a0994122d6a5b1c39721a9289e5138ec1025e3b3a5b0d0750736429a04dc0d9127e0ac405d802d01362d761f492f489a7134c07b415380060e6c0a94a09819a28225adca0901a203247174889805a22225a5c35d0dd92c46588819d03423dea588cf19034a3eea572c465080a2c42304d0f7034a3d7a301d081034a3d022fec6030c1217f463b4a21805e059a43ec10310f920e64f88a2110720e6c572483990723cfa510c1a5144220e48574a21819e2d2c1fa8421073628825a5d079072a4372587cb0f033a06847b54b4981a23f347e58ecd05d22b3c1978a9c96873c7434b8f30964f3f5c34b901a934326844fd4aff8d2e2bfc54a4a93834e3942531ca9321260e6482849a1a30246244d08a62935f3f4c4d78fe496231a3c2348465084a0fa2587cfb1034a3c5252fc04b14bd27ee4fd8ed295f33c2c0d08f44952f06740d28fac91c70d744718166945b3d440d08f0c93e304cc4f84a19945a27e40d38f44838f3ca40e381ab1f0d269e1cd90be800711bc57c8a190842389c21080031e7d054e54a8697152e3d4c0a989a6960316c43764af987ea0ff483d4ae587323d224fdcecd0d2e3b5a4d0c46f13421a5c4fd4a979db61a5c77b4a959f961a5c7f64a93872e0e6c8314a8b95fe0e5c8354a75809a44e2535c1610069298e8c084211e51297e027804d1e6920e61fa80cf10720fd4a4246ff8dfe0ba41758fc294a73d4c0d18ea094973a9476a4a3fa7863e6a51acfdd1d2e068c7a34a319fba06747a34a2d9caa27e43b98e92944f04d4099812b1e3d288676d83971db924fe028893e94333b8c7728e1f1db63b8409c821907f2000a509cfdd20da0e5c82d4a0d941a445c1f99108941b0ff41f7910e9413282406380cf1c71282671580cb1fa5280e5018a090196031470c4a099c5e02fc73f4a03818e033c0608e1a93ff3e3474481a91e6527ee7e98fdb1e3a0ff421049f98346069474a49f1827204b476149ed9cea3c740d78fd88d4306f40df80888d3f1a84310869e853b196c378829c93d33e6c7a389e38356422a4e7c2a5139d277e7d99013033a3db24e7d2b507320e547f749c78c3a1fec04449bf83463c52091c74102461db4a4a49bb841e44e24dbc0eb023d20de02588369367069c0d18f7a9363013c58749af872a3fc24d6c29b0435269e0bb939b1c7d079e3dd81e693433b5c2108f3092270fd41d38912887f18fc325843e933326644d08217041240fa4d0c9992062083482c49998416086410a90348a5f4104104905a811b0234489409d8caa14bc04e4993828a0c5a4c7c21d03f5240e38c890286670ccc19081310e6111ae3788371066e11acadc476b8ece1dac0ce81a11cc51d9e4c7876b0ecd263e7348f09035e3e22005d2690976002c0098912930f04d43d1498384220854814497787ea000a4b9c5672bc925be0ad91f9229a4d5c897496d871648c24b4c59d0b3209f60a680e504f9259611d89638b5619ac32a42fb802e0bea4afd37123dd257632986490ac23852052c3f5019611cc41e883b10521eac8bd80a492b300e4aa844238392465402a840d0b8e092c21195d692a75254a76494b8e6e4cd22a3c2c506d61bf42a34945802e4d123b5c19f0ed524fe06c808892771074345846692730154110808883e707cc95383d0926f120c23f80889267190431e805100ae11b2497cf9b1f661a5c7df41fd85de07f21c6c6430c7a0e3218fc71b063d24ae78b81a31ce10de614c844b0ca90c6e00b82d506f20c6a493c68509dd1d3e37e836f10c510b652f874e86a30b141b58350885710ac216475f8f0e1d7a449c2c30e76125c396c11d11261fe49e044c98e2621e442d8c6b0bb2132439649258e360db416495d120ba22b43a745dd8e060b142ee4923948e2852182d1b922824f2a11ec23d0609247e11d8858923708a411281d0922f00dc06486168c570d94a4486e905ba23922b4c36f0ad10f0e06787310e5a0f0c998451f8c5e18ac28f4913a8d257f2488c5590a41202e111830a8d8708cc1b686790556196c795880b116a383c361849c828f0dd4a85823f05aa2a2c33581e5028d1f9645a88ad11721f948a68dae921b19ec94648ab86da46e445f913f0f2a) (ReplayFast.packedGroup 6 0x2ea221dc23b1751071e9ae80030ace4c8434a8c4500060c4c21d856704aa58cc0e38af902f611aa21dc003062610862b3859e87d757140c943138006159c99086950b2631141898bf317de4aca189c14f0102146c2058ce30d2a000c2b39321188a09542c485930e820c4c1f595e50d1e2b943e6935d2c66190421484270132483c14d8a5f1332108407480eb01da059c78d442187ae0fac3018421075612fc34b9106884310ec1f58a0d08421da606480cb2105108621089871ea91c2e18692ef06211bfe867902f1e0a411c09a8bb68a27196c289849c8ccf27b44fc90871e8918261fc83f321f9180e8608f012226442487f81352b5d17263b3876b0b8b3c6c0d28fbc87c70f8c7fb44e5868211aa270c7751695134e06080c71c390ec61d884a8894f129c84643a18742306a253d0370bae41fa246c91f043609ba132c265091a067c4df448d9cde067472e447589ca3ee2235c9cf1425110e0e3892f033a277c12586971efd10ee71d8e490d2e391a1f5cee71e0e1a5c78043d7a226422434b91208757422477384bf20f90a264ff82891ce6068c78d43138d2a16b42d589750d610a260cf819d1ccd09967948e7f03523e1a126ced907363be2125ca311f35071e8b68fdc82a726cc1d58e64824718fc325843a813f18fc32584428007027c059800281eb1ba4373887c812b0b641864003813e000c3a0875d0d2a140c3fb85910b2a15ec3c180950296338c0b8851b08264c143478c1d08c6190432581230e16396461181530eda2fbc48380f5264e22120a9c75d002a1e0cae0836304ca1b7ca11825906162c44826828906264f1a091c09f0b2202540a5868f02e2161c6d28c1d0a364c1420584130f06165400187410eba140c02e81c70db21bbc7b88015135e054c0918a8b0499054e6048b89186630547cc8b3a824717ec5bc8c29050e2cda04ac7830af616542c386950b2209543fb8081013e000c3ae80150d1e30740918413188a4ecc47384d501221c8c9ce866b028a4d340ca809502a646b4aa491fd14963f1437f83d7278e0db45594153a8a209b4234823b25e5048e04f86950b223074347875d002a1e0c2bd85950b0e1fdc04080030a06048c3858e5904961db45f781530329092e3ae80150f064e74ae0923b18461b7c99d830d08d5048e347825501021d0448e8123038e26bc125846908ca11d41f5899314962682125c19501024bccae291fd05362c3c4cc8f3d1072092a235d2af05120c4c9558ae1167a302ca038666862711ac54f828715650a265c48adf1e862cea132cb6316c2093657f8fda84972d243b44095812a1d042e2825303be13841d988e30dd9071e12c824f20e60fac4b141238e821dfc368812300b9054e3a08a3b09c2071c979829b23fa041c0a941c788d22b943209451110a041c993831282a72c3c97c926d299d048e6d883eb2425027e34a80030102095404f87f70b2a16442c3857b0eba048c0a58ce30a36104c982815301e6571408b891d1846134c60e8a8b17e647f40e395491495071e3a0877f2b1252cc0ee824b094e4cba0a9c5950b0e065a091c0030b2a161c0cd410185120afa04fc691057e18f2001c0030b5e16b4325926d0af6164497a4003824605cc0bb8587000619c4080400384aa048c0aa80810f0615ec2ca858706d21a5400185f50826588c62293b3138e4e740a2835b013e4d340a982a504ae255c9a586ef1f8a4f1c32d849d116a22b4434914d0d3618c41aa8ab1066e2df20a9c1230af61a540018c45273a09549d9858706b6020433586890e461fdc2c88741161e054c521826f047652e20a9c5c504a2077c45b848c813f2c3c1e440038af61a540018bf3013e041c144939c813f161c2bd812306f6000c12b869517e6571412f8741049a1a4432a83eb161e41cc2ca85910eba308c93684d317de1822001c37b024602042bd85910b0e000c587809f0d12041c9ce85c908d1027e34787cd16b9000e1c087f70102190432980032a7e228a001c1230b2a164450481c72b8a161c3b4800315ce11642ca857b1431000e2c385910b2a071c091838106f6290cae282550af6109c504876904ca027c32986410eba059c01780e92c4a1b44ae09161000626640a989a70c05054e00a815280071d043ae9161071626645d4845f14be000c3018ba5073600547d08eee80071a5c00a80028ed327ec59389a1097e401c7e8869720050fae2058fce8757069475d4255810e31020e3c1230af6161c205932307923f3c298837b1111048e0e380b30246071c12a826904c60dec209851b028a052c34a808327661d0462286890caa3f3c9a586d70db2040c2bd939d0ff62214740838a8247071c05981c704d20954131825d0af616542c885870e821d741c08189075636c409187690eda1c8c32a8c23183a2a540a28b6107d52a56671935d1529048e1d58db10f061c2c2bd85910e821d74ae08771024619545a1815115f20fae2bd85950b22161c3ae83eb15ce11643b343eb98460fac22c8be8968715ec2ca85910b0e146c67193032a7e308c54acaf907d709944fd8b27175a401a1d5c57b0b22173c205960507920eac97a4081810201f428d41c78b2a161c0e384131895071e3c18c0d0e1619ac2c3857b002e16542c881930296466c28d8ce307d6102ca9f85cf04ae2be4504918909a6071c5a18697152a)) (q (ReplayFast.packedGroup 6 0x4ec6a149b7975e3602098cd4f026234224d9c20f04123562484c693121126be33094cc934f175c4ed499380e601c426a47598eb2350c0978d088eb304b409c8d0e8d531a0c4c946a38d461aa2297c7590a5d268e76381a31c9d103e20789a31cee06a478f49a3833e067472b49a194a63fb21ecc3ef07b24c6c23b49999fc20c647e449938d7651cc35c49878b5a1d0c21393d48e631c3ca5f8730877f0fd41df847889a747d453389a28407134c3ab8e3483f7080c0fd42818c864a12101c281040525de2f38bf492c729fc1558c62925f24bc4b18ade89bb139c26e4907920e2bca21fc69708f101e621f85e700f1074e23983fb07ea0ff4880410184b204040e94975878e522a4b2c71b24be47b231ed57f0c790a5e14b8c2e92c70cbc54f463d847e19bc31e8a270ca9252e550832f15d1007e338801e925f0ca419b8b3a92570ca419b8b44923f1c3c19b82c526ea516a48dcadb16f203fc553490795ae2adc07f8aa291ff005460c48e780660fa245bc8b715460cbc57948398e3220e245bc337116d20e638d883891c700545e348d39682300407f8c3a916f2bcc1948b5091530cbc58948a38cc21e1c3a9487da5ee1732435c78713ed0a4e6298293181521665b48fe883e7587c0f948398e1e2d12416c6fb0de22e22264c6f10991132e55683311619132616482871556274426587f9105501161618044862b173418a84c88f9b17ec93247bb86524a3a292c8c1117e49342924793a1ca3d6426790e8853b17ec14e476d8dfa252a3b5c687056a57a21b1c37d06c5191e32086470d65112622495fa8ccf199c7ff47678d823e0a3acc20b042a40da3abc4d3017e3a22061c2150186261a21fc407286a24e2180c005076e10fa04ac7b5111202520e8c91b03a20c041a4440988123f3a385d0a11ff60e6c83746678cce1bfe54b8f108d8306ac7914667833a3d721e8c6010f150f3e37e9402810f0f441e780872b3d182688d8f7909a24432301c69312c9090e37893ba83ef090c0fb45fd8e1e528439745cb959e17e456545c98df612722e2c66523d5148e32086470d7113965aa87d91745129e322863f12a21aca241c005076e02cc04f446d8e1e0b14ad9913282a3054490c440f9e1a39ac0d18f80853f104c20786ba83ef07dc14f43f9800a0fe41f68df488d315a440d91488887148c64d44298dee1bd457044258ab20faa20fc05100ae119215cc88508d10ade15b82b901110aee15d82bd01110fae4508797117e18bc91643d79a42069470941db995e328c64f8ca703b632a217dc65b0d810a1614282910ca909367ea824d1eea068c75b41cd85f607321dac88510d50a5614a8858874b0e9473e8f2703523e121d2c3a51cda068c78943a5833e067472d435586aa1d9c49581a515250bde15582f6820755ac14d91de8137026c08190a485b71ba416d435b819625da10ec381083d00ae9ac802a82030874080435582aa1daa0e5c3ed03950c4e53181c6856704ac4db426980a223fa12ec4250769096e388879284a3194c469424d834a069c7304041808241da0e3c64b0c8a11a2070c0cb163901764f8805c805b0acc15880888057086c10182d70615000e34a80030ace4c84015814b28464554af2868f0da202046228f910a36338c572840b0f9a4b343208429084e02ec907828f053600b40ba8589088500b62e5825b0ea605a4016892e81bf037c7c68f330356408206fc5c5033a06847be405daaea2f9a016c3d70c0a037c02e802c81bf448c0d58f7e80bb4e4434b853d094e2f62016cf6d03564452015d35d00560384001856726421a54af2858500b900ae01580e101be00b400185670e824554af2868f0db6167c130825d06f252b4525809a8207069c0d28e6681c300b401580e10b0a000c2b393210d2a05e4622844281c3159c00191550db61b7c34795e5038e00ac01680e10e82040c225837904a609a418884e48207159c001802b005a199c08180030ace00b42e441c78006159c016859e820705dc1d2809a805b00ac0018567029e060c01691550dbe1c2c1a0402d8b26000c2b38695005a4c8402e95e4805b053c671802b0306159c00191550dbe0c3436e816b0206061436887570b264c8457295e5005a0a6c14c868f2562483c34a8463188a221411e89e9049a1a5c0e3424da1d60e5486941c7905a438a070c0e10b3d00ae015854d0626000c2b387590055054e37e8512805b1a3c2c98ae501ae02ec0168429254104a60a98f2c81373ccc81081af1d1100ae9ae802b054a0c4c001856726421a548aa95e50d1e1b4436f86dd0db60174237840f0b0a039c8a1809b1152066c0c9836902aa0d6c0b38b0f004649b4465846d0c821d4c7e28381278e01d424e8513115a18c433a914d06aa2de204dc957051e4fcc1c5825f27a50176572828f21864f2404d402b8626071c2c283eb0d2a071c2c283130006159c990874122aa579434786d10dba1b6c9288483005611442258c4504b652b4094819b0326055404b92f306b60a6c58781671e7a03a45ad838714be26641b4805d0702094430185fd27222da41d58075093a093415688ad0dfe453429e93cb16e9180e86992c72119093630483ab055a1e743dd810904990de61bc80988057071c2c285670006455436e92512bca0c4c99082550336064c1ad8b0f00560e2c93681ff104e) (q (ReplayFast.packedGroup 6 0x71a082c00b1aa2079c22e8cdd0346347407c810c811b1b6c37486e10b5a1b542b191d48077002c6a8803b0da6002c68e819d1a6a01260828a4e807700140058df1074e37e470083f7037e001c34a86450c7e33fc25d80490d6e00ec0f38269051633740468cb883cf002c5cb4049801638040028cff097637c40278df91aa204ec1fb803d0b5616b4ab78d930076012414582710bbe27a44d991448093002c67f8d5100c2065469a89e912aa083c6b3403b8016380400284bb07ee34743c8827e800f06fc00580050db6192c37385ab0b5a185401d822b051a15fc29881e7000e114426384fb08f604fc13789371aaa3814102806107ee12dc09d804883cf06fc146857f0456002c241864b0dce002c29885ad0b561854002826f1c0a12dc0f3428d845616b42d58615001600141db8123051a0f4c172826f1aaa381425b8bc5177a2efc5e08bc30de2197438886750bb221dc43c879511161d2c1cc88ec85cb002c3739142851b002c00283b7024608ac2d685ab0c2a23cc0e9826f8b5616b442c86b115fa14f45eb41d3800a0edcaac8d551c0a37f46fa8061096e0e9c1de87db1076074a115c1bf001616b42d586151c1a29b435841db801623ca01dc5ad0b5618540df8005139e063c01d8a090d6238140ed857f1c2608ac6fa83a7099a1832115c45114bd079e70986e71c0a1b6c27b8df5099a2ee20edc00b031e28243588005076e048c2cd8bc517862f041a18a72838f06740d18d35020a33720dfc00b0b4612040c6418f8b5a16ac30a800b000a38047068cff09761ac20c6c00503162974137418b80163842089c05300ae264c2f58981147a16ac08980aa82a3014402b8a4e8017002c02b80530db61b9c2a681510ede1fdc30c41518a9a002c4c9805700a601cc2d585750ae215cc25385eb0156260451e811396062bf450340ab8bd6264c02b80530b5616b44ee8a01142214dc51e40a1845a4ff201dc9c70d623552005c1130142002c05586af0b1616142c6863f24fa18fc36a8755000a16ac2d685b11aae38246e68e1700c20fdc09d8a291bba2164aa2887506e200ea089c18d014302ac005858b0d5e028431f927c8157002c055858b0b1a063450640ab8016162c2c68c59014316142c582e48017028418086450016161c2d5863f0b5a02ac62d86b31c2e2bf44f840ab8142191400585870b1218fca388a0d1be616b42d5828c8143062c00585870c8a18fc0c780a104b21ba41888c5b0d66054426940a18016161c0c785891419002e322863f0a8a002c2c78577030e06040c281bd037e23e413882e50d6608ac32286db0eee07ac37385ab0b5a185442380b109ee0e442d4400b838e002c0ba818d0156277c17e81db137e504c08980a11002294c0f38d4d194a34f40658a7483cf02ac005818d02ea071c0ed89df0c6e079c2ba835a8c6f16c42d7941317c6044c11180350142022c50c83970d2a36a492b8cae86b734ac0d08dc683cf079c2d042fd8b5616b4ab785a103b6079e9058a2913f1076eaa28be2838f002c0c680ab04e1002e2a780ab03b623e40c88271139e277c00281e705fa15d40e38785282602c41ad82e117d620cc6a68d4f194a33a44e38d551406550c00589590c0e18da1adc0b110660e446ec81a719a5071e36d86450f121dfc4ab81c685fb191431f86b305cb00141db8c4704df1ac48fa41e78b5616b430a8c57080e02c44198a4e83b709bc12b817b0156153c2d585ad03ce15d4ab782e506b61e144e780050dd23dc415a8a7d03b62954509839105f90d6e12b85ad0b5655bc36d86450b621e243ae877f10ea294c4e7800503b6207c50942fd9bb2068469642e587020d020f3c2570c8a1ba431f82fd05ca079c35984d283cf095c4a8840703cd0bf612b89cf06b509be055854f04de0bf240fc0150d62340c65e8b3f1a6d1ac62d585ad0d6109be322864d0c7e0e04137952713f61adc3c4875d0b5616b453080150d634e444fb42fd8c8a16ac31f85ad0d721ac4146c61505fa30fa055c54d0a9e277c0c7818b02f2217c37485b104b20c4447c85ad015603d41468cf315a2292c43a81d7103d217e0c7818b02f2193431f80ab04da03d49f88a3a86b7217c00283b7188e0d6a52fc1a719c127c602e8be4903f27c46a28061103d27de2d585ad18490126002803d1c0a338402483e08d3b001401e83b707c2013434e917086b700146ff8cbf13ee0d6a358c6450b5618fc2d686b90c2a1ac4a9584888d3b2d9c6be46198c3226020fec0050dd216ac12c817d0d3a359c0fe8cfe94bb12dc7044837896e20da504ca090009294e5298219041a35ba529cdb5041635f2525d5891a8d28365068d56948700141f683f51bd928c6099813919e1079e4f680051aae37fc6b58d051a7236e410881e7288927b64f6880114f52866aa59588942735344e3835a85fb00141db86db0dce1b842d586d5044a0bf45804a0d9b320e646e64a09896e12fc67e49ff80c235340688d3e93f7193431f8e0304dd27e66a28d2b033a34424fbcd6b040e35fa4f8cd450276370a01dcd6b007635fa40fcd5f007635c22d4c005076e376440f85a8936f26dc5d7820f1ab90026002804f001237c46f686a71bdd04c657d8130937f26fc52e8d4e93db013c0248cd693d30e04a9349df800a0fd41fb8df6939f55b4ac049c7800a0edc63e49bf827a) (ReplayFast.packedGroup 6 0x2372008c7150665002e390889280131d1431540078c5a147a002c13300f500060008007000a15f42c9841e800b000400880188003001c322863f0076004c000800b007623cc00380050c7e1b54004803d096e28240bf81690eb623e402e403d80760182004c00b000200ec4798007000a002470284b72afe01240bf8169007900260058001007623cc00380050b5616b436a8615114601340bf816911f2002425b805d9a66370c302836d0a7a2dd2026c00100161b542d685ab0c2a228c504804980761b6c37386e90b5616b45df8bbd17862f1438886f30bc62b0c35f86e5064e2dc411c872e807b23e4004cb71178a2eec1b6815b1a550006026800b0076001c0028e0107ee000470680090d2a2eac02e8cb9009205a469a808f24ae00f202ec0070016060c0fe8dc48013002c0008e0d000e18fc36a818f0d6205fc3ad8a6d1c210006002800b1c020fdc00385ab0b5a185400486951bf2017465c80cb08f220f441d88290f56000202ec5ad000a002c70083f7000e16bc0be816b19fe34d425d80ed246e131cb138df1099a382c2c1818a8077001c0058005076e048c2cb8593090e0632009c5950b2600ec3598012809b001c2ca818a8093002c700800519fe12ec030403d867a37e201dc5ad0b56185400385950b26104c2534001800257f467f808f02d234d2004c0070b2e062a003c6db0dce001c00480110af200ea008c03d090e004201ec0490016264c02b805500a600141db86db0c8a044c055809f161200f43588b03096e35e4491403d87f2017c002803d1c0a348441b8df4809317ac4c9805700aa014c00585ad1c1a35ec6f88791134d00ee3b787f68033002c00283b70246004602b8053132617ac4c08a3d00aa16b44ca898b00c214146bc400982a2001eabf8009000e0044240800b000a0edc31f92150b2215e432586e7001614c400c4013809247d2008c007001216440c54009800e002c002803d076e191431f85ad0b5e048c00480132ab200eca8f926d080a0044172851900be0c4c0268d551a9a3424137847300961adc5d382b7107a036452a87a111961d62026c00b000a0edc09186450c7e0f5c13782bb0d6d01262d685ab00ba2f9429b8bec8077192c32284630026191431f80070af61acc004800b000a0edc09181db003309bc8fa4013800a001c01e86450c9616ac31f85ad18b6185420986b913fe1a54ae984d50af6081411080131a9a34f41fa8479009a20f43d087590022118a009c0070b5a16ac62d841309aa089cae98013002223d451d4013800e104c26a8221044e081404186450b5a16ac30a863f18b61ae42bd95d30d2a002453d8a430dce27fc00286db0a36140451d8013097e2a640c4801901162704002803d08f220f441d87a10f5604e4afe8cae802728ec326863f187227fc002803d14622a6403587a3102e004c1de40098016001c6a880091c16551c00881a51a390026005857b1c21001e0038481007606fc003878503d6002c00283b70c8a18fc091859b0012023420386b7009202d40498d4f1aaa12dc0304093800a024c25b80a0816b0234042810c8143346c0d1819d1bae336c4ab8d3281270f4c0058005076e048c03080f4809318fc322800b0b36023420386b7000a0edc0918a0908ba024c02480611aa9024e005808d010a13c49e18b968093002c00283b702460124030c5ab0b5a54ea024cd2103463382004c00b000a0edc091803b037e001c3c286950c8a16ac31f809300121adc20a80a10092353c6aa8a8f096e2ef2024c007012618fc32281bf0d2a1e1401d80090d6e00141db84150142018402484b71bee38146f78d65074e16d41df40a1aac604545d3404980c200141db81bf000e1a543c2803b0126002420a863f0c8a1adc4ef86db0dce012409f919b056e2e9c3728beb2502508c263839103721a746eb404980c200141db841513be1b6c373813109fa074ca9880490142346c0ce8d32814327b4002803d0742200406c918514a6491c5838dec8013277c00285ab0b5a55bc4ff80091a9e352c6a684b7074e02d41de400993fe17d4005800513be07ac05084b702760414a1184c70012071a050cd9107320e6c6e180a11b55041637386db09fa04c44ef81eb020a002c00283b7024616ac2d6822a820b07aca9989ff038e27fc0058005076e048c0f5803d01ea0e9c0828b0707b234340da913a8127024c31f8645000e1adc01d81cb0c8a16c40c981e68397282400286db0dce13f40e58cfd1bde11f468d41cb801600141db812303ce293c4ab8dd3020a344a049c9df0076001c34a81bf000a16ac2d6956f13fe024c6a58ce91a9a072c05ac7db107611e2049c5ad0b5606fcab7803b1412273c00580070b36277c3c280b5012508ae6c88399178a2ef435a8bbe838f001401e850f07c2214441780f5074e1a9c1ed8d8f036b08242f640b58c8a16c405a819381f209a423340b593fe17d400581eb032a064c1318a4f077203a41c0953901ea2a644db9534812717d450489cf001600141db812311e6154c0f586db0dce13f4af7809302aa170c5278763016a487446280e90f9e06d407a81052b5e33f2082c4d1177103d60058005076e048c2d693ed177d024e005819301ea024c1d0403b800e12040058d51000e191431f859b0076023404284070d6e04140e38d1d021b03c408641c78016))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee2119cbd316e629644bf897d16422f441b682332352453440c880910b6497416487e10de20a1c07f926500220aa415389aa86f30de41cc83b926562dca1dcc36d17a656549ad8bb887331d7486d801517710de65e88ac5066e0d04847837117a61e0c854433d8bf62e3217ac4970aae25ba169cabd0fb22aa2167c3370e610a8626884cf2171069e0d38147158d028688883c3202d00f600482cf00060954b19857126ba00f49a380a1054100f62b880810b0a4d748fb803d241e090a167c0090ae2151412a963326ba037c04d82a102ea05ec04b80952c2622dc497883922bd0a868688fef034a3d52121c33d01bd07e614f86a883733d6487481a51fed06d687c9001034a3d820c9c65d17c904e65a98c7101fe2e82091c0172b0503d636994e5061902c633281ca8013024c004878509020e6201ec76b07150026049854f007a02c407a8009088503d62a7803d016230dc1e78b6e816300f42a6854f178a00f42a6854f165a00f407a853b0a9e153409185590a76153c24a854d01624e3c0aa931d0a41048e2ac84950e3621b41bc8ad081eb153c01e8545032502c624a886516fd00f62a6803d178e00f4049854d01623174004c2d500120aba058cbfd05ea2cba01ec0f5012600f4004c37b047e199405881790011044e1b88ac681eb14ec2a68545012603d41da853b22d61254938880d163103d603b80f502721c3c0dc86210cfe090c3a48113115a120489585530ab6048c0da94dd23be0f9c030c4a303f201820dcc8ab16e9069e32e8bd6831f1dac0fe844b054100f601e82ae821b304c5ce848901fe2d3a07acb33124a2e0a049c5450a9e03d4049810d182e4d6c2a78545182e48fc5a995a1187a31c4282832f1ee65394864410d812604342a293d0821b024c07a875d0a8a14ec0868575031e005403b94571166216c60a81a70e6a123c932939d008a2e0c60785f507122b5c00b82d2821b024c07a85450a9a14ec91f8077021a515c459885b17922c8c19c8bdc822729141678a82821b30545998c01021a52f4608409381ea024c089875d25b6044c2a6854f165a2fec5e981b92421062e2ab85050ace4472089c54d0a9e2f12049c0f503161d742a683b901ea062c3ae80150cb603d40c581130eba153429d8bc301260544378832f16e2515ca1088b514ae21a494795d507a72b0c1dfc1471779044e2a6853b0eba044c1dcc0151781044e3ae80150eba2f0c0498bb90de2125c2ab810d28ae2efc45987230d1249744258112831703d491f818b0a9a4d1c2448bc1179e0ce42ab88a11139062e2a6853b247e062c1dc86fb28ae22cc456884b09fe0e9c58987e316e50ee65e18b710e6a2c7a0c5c18b0df6515c45a88ad100a47e42b394bd241e0ee42ab8bd1164229649d88bcc877328740aa926b06671b7c7b8418b97862ee458f810d297a2efa07ac54f0a8a03d40c581938a9a2f7a0c5d05701ea15142a68bdb031603d429d854500ee515c456912b116a21a432d8677032648ac2d0846f0d3217d4a2b88ad225628142018bb51875062e07a85450a9a2f8207ad0570a9a153c29d818b06660ee407a84950ab249c43f88b7a81eb03d45e043b996fe49dc5e240f596e2056c07a4333831615342a7853b17fe2fe45c0865b02a100760ad86fb058a0dbc3a8801d115a18e4833418b866615342a7853b0ab20ee45968bc517ee21b424a818b117e4e3c8eb815512210ee61dc91350e361fc49a343b987722f049c7815501e90cce1df854f0a9a14ec5ff8b2f17f21beca2b88ad23f20f5c2a985570b422f5419986d317fa0f4c17a43d7965e28740aa938f05ea2ff21e9c377271e4bb43da43cf85ea326a1dfc54d178d0ef633b85590ec9062e24a86770fe22cb40c58ad087732f145618bc1079e2c7a1dacb71075f2f0c3ec8b1e874f2dc45be850516e50e8654e80ff159d0e662b385a086f30b0c292435b86da29221a7cfaf1e2e13447da433da5e6026a199c4f908a2026a18ad2b70135000600086a28627000426e430780021712142c0010509073600081cc860300041bc42538002094a04ec00101390bf6000895285f7000421142e580020c1a16dc00110410aee00083ae857300042df42b780020d3a14bc00111c90a3600091dc851700048c3427180024362137c0010e1109a60009492847300047c9422b8002349a0fec00122b507ee00085e483d7000422f41e7800211520edc00129290266000809883a700048c541cb800245fa0e3c0010ca906fe00086ec8373213419c41b591a62e3a0d3cc13182a1f34608418f802a2cca091c123031d064e2a9853b26fa500ca2b88ad2256220c5a8418fa3c22d320c6c6f10df630d20c5c71b0586060e292915882a30db4216413f8d1e0ae209ccb51124a2e7a098c297091104a6000874109c1048e4928a32822b519497141138e260cbc08e84d90645041643e8104821b1bc4a2b88b310b61cdc33a85fb062a1f7a082c711015503d62ac82fa816b005461740ab8cea4e52051cfc502521cac05187ed034e069472f40a39d624052050c32f09110176333805d0dfe1d9a04fc0151865024e00a8b1e811b24ac4a5408b931e07ea041c3fd087d01ee1b5891e80d711242324061883e0ed202fc78310d501760d086c0809b028c3ab404986d611b201ec66505b500ee3788428803310bc20440138702) (ReplayFast.packedGroup 6 0x41b41028ee705de40a400f908d041a26b481b401fa0da3b9c177902905c257845cc85c7003e360a07cc0411e8e3b9c0698e3b013a06dc51a81a52116114c841807d070a03e425c90850242003c17091a282431efc41a847281f31f7441d847281a701047a381a5211606dc51a90771b364fd4ab5845b053640dc042820704a640a2042c0411e8e06dc1258a35034a422c0428453210601f41c2804b02664ae204ec1b70082092c235809d02ee38ea04ec0411e8e069484581b7146a092c23581731dce416c229908300fa0e14025813322720cd4a158472810b00e401b8ee702e238ea03ec3ef08ba41fa020c1450082422c0d08f9b01f24bac0db846b02f61672020c145210a049426384f120fe1b4c773803900fa0fc40278053026606dc02083e109720024844407d819e030484184531d2d010609284ed09e6034c7cd807d1b3608140ff905b0a5e08644c181c9211a17cc09081bf010a1444020835d052a02740e686410b821fd4129936a808306dc02041ff80fa4baa069c145024a13c483f84f3098e01f40cf8e9720ee4bac82d81ff0542067c74b90850266034c16e41ffa0b608142978219130607240ff829b211a178498040d3819e00e41f8804f0b6e034c3df833715750496093807d828a00c401480e901e203e47cd819f1d2e41dc1c2846108a61174841907f009e158ca7281251dce42146cd808500fa02ec14d82990a5e572c3658b98828b0a8c0a24385819e0b762299082828b051484581a124723e6a099c12d02663d1c150c6d31dcd0a16267885484a30a847a740e7851a0dec12891fb048e08fc43781df006602cc073948b1c6e0f32073d1fb05220dec11f886f0446039c35282be84a30944134c2dd02ba3dc2128c0b306f608fca0c8251236621bc8fd82230ce21d141348881050a20c41c2426981660dec11f941904a246cc43791fb044619c43a2826907310e9e3f38aae873305740b08385006a1a944ba438584a24f2415f811701c653ec0c883c714d50de60b691fc86c3198414543398f024182196c7210e590c8e4ea89e70f2e26a2190c05305110c7625c850e86373a3418c8e6685e30c8439484d6859b1a3c74e852d24a10b2e91f856700060a9a160c48108410a9e004859c84d70db43f2849c8493156c7ca93df2789090e121870f04920cdc1b583c1058a1bdc9ba83610fde20645428db3073a19c4059823b143d092657a854d06da1ecc8298af0848719b42a8937301660e1c1218aed0492425c5784249a76e526c2379478848715449b9870f066e20741b583c114d2303c80c87c7182508ce004859a8427014c95641f183b6049a0c1c385135d001e003818283970db42e4407b96f626441248bda8093072c58f81cb036601ec024854f086e2cac59285050461072e0d9871900f646ec4608049047e10f4532885b0e321ce40e5849306722b3c3d38be703ab153c21b41cb8e321ce45dd8ac30a9e125c3d38437177901ee02481b300f6153c1bf83ac80f71c644c8824917b615543b188c110b6122403d8acd066e3e545e0407b8a9e10dc5f285a50e3226441248bdb0aaa0dfc3b188c10e72125c24486f324b20b0445f91d724ba26343ae8945063a0c6c32b81550f16106429385f90c0e106c5948393065e047416582cd04ee07c41914049839629940d9804904262b3456787192376230442d807b046618040ea423390862b0a109c04903662b3c03d878711462b0c97e86d11592156c9e282131182172c85a4213a78a51b446041d5a6e62b2203dc53b0a922b0c563849324e101260d9871906d60b149ba88190d9e216c3f985dd12f22f0c02486f7066e40cc03d8db30a12141c362839d05e6033410984990f45072e0d9855b0e322df49e288c110b607540e58ab083ab2df41d3913283972df42a78017088a228c1d38b7704622dea0d9c1b317a6153c0e5944f1589072e0d98bd304662f443c38bcf03962f5450288c110b61fcc2a7870f0dee0cdc81987c70bea2f2c8db843703aa0bc45b9423383663fac5e941cb83664c1c5e941b381ea2dcc1b68bd1036603d45b995b9116622b445c925d229a1e644808b20836706cc07a87470cba196c5e58bcf139a08ca0d9c1cb179e03d45b98ac506de2f4413588b3115a22e492e914d0f322c840d993ca83970aa45ea8785158a2f4493582a917aa1e1407a8b7306de1bf43918b21179a0cb42e88a592a1a17d44e8889d27cd03d65e882a917aa0a9c5e7878516421a0c4c0832f06f20e2433281cb06f60e6400b82d52a1603d41dd958f287e048c9aa81dd04860ecc09443bb802e296459089810616086c0ee9041076607b48b48bcc87330dec1548bd5054e2f3c3c28b21065e2b141a083ba86f30aa45ea82a7179e1e14590832f06f242a41bb8340854f2f441cc8ac528aa22cc42d82a705522f5419b85cd179a0114590439985522f545e88b21028e4cac5e583892bbe2962154cb2107320aa45b943999642046c562871b0731046e38d87370dfa0b0c1b8832907720f0c94e874b0e9a188431191b912ca2304463811b0fe6497492c8799282a0bcc3d29149041e07040ec84b3285250ea1e1c71b116622b445c925d22561e649e0886d034a45221dcc32906e21bf4ada839d0c42536c40d4399930223ac5dc915f17910aa615384b481f7024c2cd40f5824e03ec07a42a78df6)) (q (ReplayFast.packedGroup 6 0x7342a99223117e475c46087390b06015c028940d13222654afd86f10ca62614464804700a2014c24b94f302aa05140ac815b02ae09941ea8471107a256c635878f058e22c448241db93de22844de41cd883e159c0bb41c180a2014c4d04189907e26920c3c41f030e1e143c385830af615d4037805700aa01c40c485ef0d0218441a386ad095a154c02b8055004e014402980730abe20fcafd89090796105c1c9899d0e16186c1918f5b035b12dc4bd4189907e262a0c3c41f00ae01440c387fb031224ec4d24189883e062402b80511276158c024899c83131fec3cd41878aea154c02b8051142228542b3848b14361c3c44188c110b6061c3cd8a16830f061c43090331229061e3c38a110c024dcc4fe41818a7a26a20bfc213114e51d43f48995066224b20bbc01513a505ce19b840e828b015c02880530749039634a806d00e209dc15580e481b3065ca3e819a81ab413451681a5033a3e9205cc7270d16477c9da8a470442104c28c8145126e022494a84630172035406c8641091905169da841323be0884393868b148e4b3428c93b3126e022423184651262190405c86c904361b5c2e9404d85921c7c026887a820f18440834143865e0ca4069412f883a04ba099c01705b206fa097c671038d04962c380088243151405a40b78e0602da05ac2cd0eba03e4090875d0f0a02d404f8015066e2e2c9618a71167a1d0c2138da50c06055499e8c2082430054570411f8d0608aa088d61b272503e607c940d03ad03e676f836b1e7503c633282b5295e072413640ef86fe14d2069d40d159d03267d381a121a1024610a82190d35001e38184950e360b0c0034085a69e4f6439281da809b17d416840258b46167c0e996228037006c751806f00e20d1a00dc05500a6399c18d80f1004a006c0488e4e8037032470e803701e2015c756806f004e01c407c8e89009a02141f983ed07de3afc7558eaf286258ac74585b30036034a042c0f100aa014c7468e67025e021407783971ce605cc75340f99c3a03c402a805306363a341058e67025e016c0b48e73035603bc75e811f0f8a16042be8eaf1d6a0feca3f40c982fa06240888e88804b03e4745802504c609647538395003d0096170802501f23a2c078805500a60c6c746820b1cce04bc02b8ead00b6387401b81211c9e0acc17487c91d4e095c00f80c9122e26c41f68ebf18063aaa090c2e126cd04461cb8ea681f3014c17582e71c9e3a9c0bf8173051103c60298e6700ae3ab42688eb5098e1fda069c0551d1a07040298e6700da01c418d80d31c9e4d9c17095970fa21f543db87ad0ffa393413b80e5857e007a069c2eb01232d94159408584160c64401407da5da11aa020c40712ee179c473401f80fa3d1c00f8041210a04dc77380f1027a4bac82d4041803e01f47a3940f0082508ca728ee7026a416a020c01f00fa3d1c6cd84eb09be06fc00b919b1dce04d41a0905a803f010403e8f47003e00fc7cd401f80fa3d1c00f908501a613a483f84df0a2e13ac263857d2116164c84180852112366c0d6940f1d2e06fc06b801723363b9cad8907d01ee38ec9fa95bf0121034e00f908500fa4d747a3401f80fa3d1c1508041003e0214844850300fa3d1c02980d312d242341ff80e5098e56749768f9a81cb01f4a728f4681a701f47a3801f02860214844858121060fec0698f9b2c32567200fc085211212e482d801f13ae3e6c020811105d205b483640d380fa3d1c2b18538803f010482d801f1c76021484484b90f86210425e908d0f7e1f5c03e8f4702820374069841101f1034e06987bf106a420c1fd847281a701f47a38141010a42243e1884100c6586418e401f810a422425c87c3108212f43df87d701a6423403e8f47003e3f74208814101ca03e63558939044e40dc81482eb27b9034e3e188410f7e1ebc2818085211201f47a390830b460fec0a0831d2bf2131c51f408580fa3d1c00f8fdd0b1a16240b781850302061c8428f9b1c763b9c8368769026e2c7455d84a105de416c9f8902880fb01040428f9b00fa15dc4f1407d80fa021407c908501a63b9c84183fb1f3605f471d87690605034e84480851f36048425c80d3210904860428f9b01de01f484180f9210a16641fd923709a241fc22e81a91d2d03e60428f9b01a715f44f14085810a05a4773408581a63a5c07c812b01d60212069c0f900fa420c0b58e3b02d21da4773812b01d6034c83f83ef08e6267c08540d382d61164069907d080201f40b782ed2c0903e6069907d00fa05a4773816f211212e4842857d081603e40b594f90d26024420e82ed06a503e60b781691dce422425c90850afa422c0d78e9681a70edc0b480d3173216241d540d382d23b9c095807d210605ac71d8769014a42242bb858921160a148424085810a0276a198274810b05ac71d407d8b02422c03e81af08a23a5a03ec5812116164c842858d211241fc1f8807d1dce06ac0b48f9a80fb133c25c827e80833f7400fc0d31c7602740db8041049628d47a381a52116114c841807d070a012c83b8133003e05d489c8205029203cca0881172052005c103903727f20a6c10082cd12da15bc1d88128803f02140208f471dce03ac069809d036e28d40d2908b0496114c841807d070a41dc099820501f242240bd801f024250ea00fcee701d6007c0908108803f) (q (ReplayFast.packedGroup 6 0x222051c0a301cd02e62b183e70171061e324864301b602620c0c39306c505fe2ba81338b16163c2c380fa8037006c0994125803604920bbc01b046505ce00d82a681cf006c073416780360b2a004c01b001100f600d803c827f006c09f4157803609f204ac01b012900b600d802c828b006c3504121803617fa07ac01b085502ae00d88ee8147006c10e409180360a5a044c01b0789004e00d801280e7006c46b40718036233a037c01b2b8501b600d87ca80d7006c4434057803614a202ac01b0765014e00d887080a3006c4424035803600d2023c01b0111009e4cc8f2280471bc432d87491166216c45a8869100a169c33a85fb0fbe214c38888ed0b9a008c0488699027a105c813863b0f6e09e40e281ee804719d42fd80ab29ce1a62010d4e32b71006e010801b008e0144029802300aa26a44f28027024205142c6847502ce14f4a7b80f480ab006c023805100a601541038051008e006c02b805309f2164c1aa4023808e008c7f580558b2215fc10940238042006c0238023004f014402985970afe0d52011c07300de146c4f089a90a9e008c01380712b2a4bf408b8157121d0086090801b008e00842c681448043048400d806f004601ac010811700aa011c2cb84aa80d7011c23d81210146006c0a285930b2e2674036806a828b014402983548243006c023857f03fd028e00d876080ab0e1c0ca40219266218200dc055024214ec00d804700ae014c05184f9004211ec02440a38b22028a02ac01b02420154023847b133a076c07ac021130a05fc15440558242011c02a816508f62674036c1db1309015600d806d02aa00843ae805700a224cc4138239130e0e442ad8055208a0644403814480db01bc036807100e60b7a00dc55f0242011c2bf853b00de01b4038807305be12ac0c38563003603d44f2401b808e15fc2c08579004e01cc1e4805700a2014c00d900b03463dcc0d68f6682cf27540c089e482a74f1c497853d116d048609080470b0204840a9804700a2014c2bf888c82a715cc02341218242014c028824d008e0144029858b01350486010804700ae009c029807302d205bc2c984f90b2e048423d83c9220a26a2090c05700a6156c7ba910b09a24462051c17312661d4a010c02102ee1fec010804700de0144029807100e61e142bf85970b2218741a380a281cb1a3c14640a3802a028c4e140218382073401080e506ee01b40388121057e01bca85856712660d1c954846a81cb073401081211fd61fec038806f067e01b415f805502a603945088941123223a41b8832903da0dec81c40e580e201bc19f80e506f6233446883710419054e02a8a25129e248419488f103220aac818412187120622010c1cd1fd61fec03780230042014c038821b06d20e0419f8153142e0484512894f12e224844fa82f7065223c4962816713ca056c08e8f0c82a7073410d836907021fec0a98a11128225ac48c83290ba223a496289dd099212220a9c1cd04360e04023846f01ca01c4037833f1312054c11088cd11a20e2c812422180aa014421d415386d21fec02982a504be095c0a9822113b62454194811d1ea908863fd80710cea0a7428986ef0df244dc503421b84363fac4a78971139603fc517421b808e07343fd846f00ae014c11092c50436000c113836d1252258408e8f691ee6159c383422780a2006c02b805500a6410c8708f5921ca13444ed8961126a26a433a85d703520b249d081ca8437008c0108053128225ac4ee836d043604740b389ef02b63c3a110c7fb00aa0884508894111d225ac0f6836d2085088607288d506da0e2c86d421b80a2014c2b090ac841b01540298f5920860c6484e4153928224f447e867502a507fe2c081fe840f160414441ff80a20c820edc53d12f505ce03780730af205ca0e6c481008d07064d2818788f6011a0abc34902ad01ae02b80530c11011e0c3940d134a011c0c3806b038250340ed81ff039a26120ffc3bd12f5076e0ed854f1339076e255899c839b157c20f41c183823fac51241c19456107c2af856313de27744f589bc832323c450b81ed129d062611a838d04e1061e2b3841e80d701ac02880570aa611920b9c88f0a3505165bc892903da2352035c06b083e159c0c4406b808e1a5420f883f00a2015c03585f5132a4f144bd88c110b6210c0a2415984b206420abc3cd0ad9011e023815702b212243c38a2e82b3011c0ab841f030e07342a99223117e475c460885b0b0615d4037805700a2014c038855f0ac6122c0ac8a2513ea2794afd84170ca653cc0aa815b12e222c41a4817312410566430878712320cdc97493731401055e03881870baa107c0e680730d2a187402385532446230c43988c10e2e1ce42c1857500de015c028855f0ac6122c0ab89f313c228bc24b886101a60d249b98a070cb217dc3e9870105c607020abc41f0ac601c40c385d5039a01cc34a861d008e154c91188c110b6230c43488050b0615ec2ba887f16ae17ec0ab88ed0d3e19640ac89e526e627620acc3ef00a6210c0ac80c508e620ec3f5853f2036068c7bb415780ae015402882a51212055c421815904f6237a0acc05100a639942688eb282af0aac4704047839a1d1c3ae8c2d083e011c0a2c56313ba20fc4c04047883e157c20f8187039a154c0238417244622fc02b80512bf6076a023c41f030e) (ReplayFast.packedGroup 6 0x93c13081e6806342746e7820b042a0864821906d006243aa099c04f00b604a622e90e0822f033c0608115a1c6114c753410782d206ac7d4410382de3ea2080c3f107ee43841d490de81c30384a1740f197ba14f45fd4031a86200c417d40ef8e4e146a071c3a9089e10d42f481cf088e071a06dc695012502c628e8188815f15942b5813323210036025821105d6256400787b10f7e00344a6408b9c5238740d18e34810b00b45ff401d8a7a007203dc55726d1017e2b180b929b9001e2ac800680ab155c1a7401b893e058c00d40478dba31fa017d40d149900b65329307005e0e1c01680470d1a1b641574047805e00b40238179030101269cb802a808f00bc13480550d2a00b41c3873f0c7a4f2408b90c3047e19bc1398223008e038c2a7819a805b00bc02f80e7009200bc1348ef300a21a4c1c3854f0d1a1b643398433047e015434a866f0e7e158c54481eb07be111c03d863d056200b40a285190b3501ee057816b0202166c0fb8519062d017e337802f01ce238c077402f805e153c2558783002a296a017c02f098600bc069805f06d650343638bdc805f00bc02fc38700bd00be02a802f00aa0e1c33786f5264a01ec04583370c26022c40e80550bf62de42fa866f070e021499286f50cee0b3c28293b51721022e337838700aa02149928ab906622a92042c6f50e1e19dcaf18601237208c4a4d861329464edc460919d0a1a142c237833b055a194c11d8845098a4ae4a0588d880f71bd4387867700f61964af18601010a2adc52883370476193ca4e946a810b20741218ac680f72e6c40e8aec80ab0e1c02a805f8cde12c202ac54f0956017c042805528c2153c255805f289e0214244855915e22074a06807a80ab503404284890a9e12ac02f93c51182216c2a784ab00be0214244870f0f064dcca278055159a2f9481985f90bea4ed45f64085870e16e202ac04917f100be015854b00aa00bc042944f011628e411d866d24820e1c44a408babc6490456c4085a89e034a017c02b0cee02145c4836b005e29bc1e08717113d00be1b582e10476022c6138717060a05542a580b324820e1ca0c8197033200bc0de81168117534c3638188810b0cdc3e3802b010a49045c240858662490459a40558a9619b44a280e680570154460885b163e00ac0268bc500162f0c24781d5177900ae01583b480ab002c0158bc70cee47b458f404d80160134561837100562f1c3d98bc2809b2c7c0158bc7035a2dc4005944b0e360b5432d837717860f441df402b801600ac5dc8bc300aa1e0c5e2808b15862c7c264808516e20e2452b86790099022e02a8783178a002c0158bb928aa22cc92e9393163d02165e180550f062f140158bb909924cac5b84055a97a015401594e500162f0c5dc8695177e17ec58f8115258101560058bc300562ee43a0926b0da22c7c0b380852591013600582ab0de2196c19787150f76577ca3580f1158500ae2b284c700161a5491f95f70f0604cc5e18bc512161bc40c4802b16e20e2458f8a570f76577c1e9402b8016196c1b6815b26120b2458f401981b60c02005cbc100321a0c0058a5701162efc3c2802b16e22c7c026832f178500ae0458bbf0016295c5e08019163e07b417f8bb90d06199405881031586005c1ba932b2a160d7c01591f10312057c2ab8055023a04a479b410380322f043c2800b14ae022c5df90ef0bea49f200cc08b177e002c52b867d178e1c5c8dc88c124ba00645618897163d0066045800b14ae2f1c00c8bc5035a2dc45df867d0e2e46e416a814706ea2ef412d8bc280332f1c0458bbf17822f0c0d68b7123c2230442d801915860cdc9748bbd06fa1c143c392ce80332f040e28bc6801700645dc800b0312125c39d81031586022c5df85a7163e2f0c16186f70659002e0058bc5020e150c5e3410780162f1400c804880172f04218810315862c7c37e80191772022c5df85a70015040e0c18b710206041c5e241038206005c00c8bc100922f1c2a4884e830731a4081c18302063f8c5e3410380322ee40c4808b177e01245e2890d1182216c58f81031785060e00c8b7103062f1c0c880491789060e00b8bc1020e060c5e2410780322ee458f84c9178500665e0801916e206b40e6401981162efc5e1801917823f8c5e3867b0ebe2f1458f91ed27be040e378832f0f1a4ba4078c5f5123a2ef200cc019178e0bfc5e0401995862f04343808b177e2c7c08d8bc50cc206541b08bc30dee1e342fa85f9177a4b4400c873281172f040e08107178e06b45b881bb14ae0914045872715861a0458f811b178a50941b082b506fa473c513948d2a02040c07841bb820e2f1c5e1870f01162b0c8e688c110b606ec819410785fe022e0ed8bc70cca07bc5de861115ce58142e7878503be041c30886652a1a022a0f7c1db178e1c8c5618bc3163e16945dc86f7151a002e005818883b72b0c0248bc502362c7a0e0cbc103822f1433081db06722f1a0edc1c1178a07160d6875f16e107060e28b71075e0bfc0e041c5802e0704393865f177a2f0c0e281cd85fe2f1a0e2c727002e0b5415d81890cba1c3c2ac83770ec606ec3c541c1838207145e381ad06be2dc20e2c723151a07065dc818907062f1c2ab8681035a48045b888bf23ae02c4a85841729e906b61a581958eba0ed20c8d1a1031350345dd40898476)))) (q (q (ReplayFast.packedGroup 6 0xe6342809880371d0c00d403782320942018c4e7006100963c282c0803319440c3400d8b1e0492004c65b032500160a481d0800300147ac800100123fdc08b803e8013003487280051eb200243c984d121c2021c00690e5000a3d6400484d121c21e4c02c8000801300040028f5900123a9c05f81a900a63902004c00100c6003487280051eb2009477d80eb001205bcacd90e680130004031800d21ca009477d80051eb23ea40d590e900120614ace90e68013000472080cb006d000600690e5004a3bec00080190972439c004800d21ca009477d8001003212e48738103001a43940128efb0002006425c90e70aee00140c08f588033003487280051eb2009477d80eb0256373c91b810b07f60fdc1ff83f102021ee487190df21d6438421a87c5089e0acc07190430632436c84e801902ae0f8a000c00d21ca00147ac80251df603ac025879309a2438401480012b96060a000c0051eb2009477d80eb025600a408587c310821efc41a800d21ca13448708793098e373c034851500723fdc027909d25960854105906d2086115c020807905060002027c069040a013c875860b0b0211e4871404f829a00147ac80251df603ac095840708ba01bc753809d1c8100e60db800d21ca00147ac84d121c21e4c22e83e28053003487280051eb2134487080251df645cc25c89b52c0900360068ff7005200147ac80251df604ac01c804b07c606747d490db009e255c871801f00b601941cd87a10c2e427441e87bf001e0b84af0808321d501960068ff7000a3d6402790e3034a43a41f183ef0251016e104820f208626b4816400d800a3d640128efb025600e4025814f0b2615f42c490e321d2439c85681ab01ae3ea486d94f902d6255c14d8e41003e410c06580a504124ae486f83ef07fa438487588910f524274006902c809f3fdc0028f5907c6069422990e8804b009402d8025009e438c0028f5903561604874404f809e00942be800500d9013e02790e507f63904065806506063ea2036d0e9004a041c7ac406582d2009202dc1691f51014e0b58fa8809f05f4012c0051eb23fdc029802521ca013c0028f591fee04b402580f302e2390406383e321b6114c4ab90e3003e0fec1cd909d282226ec81640259fee00147ac8053004a437c205804f0ae2052c0b884db01b2146c02780f3000a138c2ae81fb243a0f8a012cff7000a3d6402d804f0af2438c2b883f51fee00a40028f59025a012c6e78e41032e036400b83e321b6255c00f839b213a0be401290eb042e44e202dc17100a706747d4404f800a06e201fc1a521d100c620280ef24d900a6067803121c500160148ff7000a43a48cc81a121b63ea44ab807c8063033406380c120da39040a28ea6805300c40b48fa90052439401f90e307f605f40328e4080633bec01490e5007e438c1fd800527b2131c2cc80531f5203b491b91730a9a061472080cb1d2200fc871802921ca0fecb0290e1009e04dc01c814110461ef43d09607157600c41e482e12a7d014e0148005007e05bc2cc403f805243942c690e7007e3ea40b48efb097211ec015403f800a43a401490e527b21634873803f0da63bea01fc155232212e405840298b12439c00290e9005214e47d4851d028253b4a1180fd1df614cc0c484bf285a437a014c59321c60504263851709d243841f7802900a6007c068803f01ba01bc42e822d208643ac34b85d708ee4c6c1ee4029a1b6427427490e10a2e131c2c990e302821b4c77d8135007e00a4037403f81ee3902014c20500fe1b4c77d803901ee390401480d1018a41b45078ea680530fbc02792b8800b00142be8005005200fc72080cb00b500fe014806d007e4382036c45d1d4e01660628182807f016486f800501b6427401f818502fa3ea477d90e521ce04f4ad8405b8b02438a02cc00501b6427401f8029030a05f47d48efb01da439487384b900b241b44eb87c3108205042c090e3018a12f475390eb081a24fa02ccefb00b2018c06180d1022900de22990e28053439400280291c8205f4002818521ce3bec25c803f1f523bec07680db213a04f401b90e1009e0fc43d18215042241b412c902c806f00fc7d480ed000a037406d909d027a050422e819100b61e8c1028219108e43aa014c0db213a439409e803f1f5200a487084f10322508c77d844d21c6038401b909d21ca04f48b9813308ba00c475388250f3900a601f8fa9006e036c84e90e50052029c7484029807e3ea404780db213a00140a0821504321b4c018906d21d600a403690e2807f00fc0024029a1be45cc48940058ac6539401490e108ba00a487080e921ca06447fb8563022e016ca11800481d300a487095cd1f523fdc0cf808788ba3a9a014cff7010e57347d480db213a067cad38ea721b600a424d839b003d036e2b194e4810f158ca1190e507e23fdc0278563022e5394002cefb1fee439409d8005097245cc8738031010e10e489c8e40806342741088030810f439477d80050972439c8b9909d00723fdc09d86170f3e1efc40a9477061a06540749299010e360c2d990eb01b6183a074c10901d2049a0cac3370a0a153c01e8aea800b3fdc01c909d073641b409d81950c2e49243df8004832b42741058211208640b40e4919321b500c6018902c83230fec0c1c44d21c506060d590e882c7024c2ce41459b9e) (q (ReplayFast.packedGroup 6 0x24e069807d011201ea041c0d300fa01ec04180898e4a00442b2877a810700b457080d3153e2acc2648ad480fb034c03e80bd153d01f6069807d1536020c9708ab4810700b4069807d157e1c3c041407d805a034c38784cb00fa020e8af8a0b120d01f6016875d01a6132c1988aa106da1ecc16989eb120e350454e407b95822abc07f8ae2809b013408f4061802252f202fc05f23be0f9c2b1806080ab00b402a406d82c23dc2035c4810d0a00442b3876b00d901a605591a702ca14ac03540558d2a0082025c73b00f501160a58f90807f156c027403b8f1a2de2018c559007d008600887888037077c11e86d9290d00661c08000802f57142ce401386da1bc439e862522a656e2008c75d002a00643c287830e82024c0088b15002600bc348823b0061004e5c58b87105a0cbc38a865b0cf201a415580831b422e12008c0930eba00543c2804b0f061d040089347167a196c378836d0e9609ac4568a41229a1a4401d81890ac2004c9e58a9f002e006c59840138de20db432d874b115a45343a0826b14821a4401d81890ac2055405792270006004c0108a9e80770db4897822f006304bc015401b8e4a129400d40178f0a1d7400a809300224d1c3c18b3d0de209ac520869106da196c3a588ad05ea06242b0804b22861b743bf856100250046049875d002a00643c2804b0f061d04008813100760da41b58ae1002e023c090818902b601143798c210cd64d3448e81e500e2581401882410c3e1b7c444807d0006302c0f8811d00aa1dcc788407d8aca0ada022c01115c2005c09887150e7a01ec1498565008a4d3448e80712c0a090415b4045939227141648715065e1cf49c18c2124ca1694087403b802204c4197809900fa02d4570818902b64d7c404885b008a30a401d85cc80fb1a443a083810112023c610812100fa4cf2008c2c90e2a0cbc378836d09920a1c4e887f9103622744158011064a0e741cf9265042e03341ff83e1033a0d644dc40938eba005400c878500961e0c3a0848916762e2404f80930592196c0508a6f0d2202742b287250efe02940c4815b02a22ecc984826f0df219a460f40a5a40a464424f815501ea01d498440a185ee309c34487230d8502763ae801518120274391875d002a2cec390801917121cf43c1809f0e82159cae080a1031201ec37c802b183e19a413740a198fe048424886eb1d022aac0ee8074813b1e1424480030f061d7404f865b003200545c4804b0ace309c2d38b3b18121c8439e809d22a202840c4807b0df200aca6f8c1e8143129463f8da507d21244375946508fe1db40bb80d302da05a4186409d8ace1a44966802a813304c459e8b8b252229c2049cb8906da027a047c2d702be0774185821f024501ee1648497229e01ec24b9398810f36942cd94f909dd0086a2a88ad229a0d4411b863106d61bf432d82c5261222e43cc88b30fe60cdc6d9839d073e0bcc10781b72b9e03ec3df846f0fae008430081d880bb056c1b6855705ea22b4adc862900b9020e5c58b87171232b4559407d82b6062202ec6271179008632d8020803300640478082806f0ddc0b480868033006403e85830b2e220401b837929f100de0ae816d048e04fa013c69123690066013807d0ace00640498fc52bee47c2013c019012601f47f08f9f033e3a6a00cc567006e01f402580270032166cafb935d00b9006600c868f06cd009e03e95f701261e1401b807d00960c3c04b939d017620cc95b923b00fe166c1008003268e009c04c811d20aa02747a8855712c5027608e903b1ea2155c540409994ee40ec6244037a84202648f8878500fa159c9ce91fd06d25084049808f0f064d6c04e80fb08de114401b8c05180e302c6048ad50cea0cf201bc0371e9e3d442668f4c813b50843c280030912140c3c18b3915ba301c01d811100cd0266a10809300fa38f4a3b8f9f20d23f82049c341011f01f4995408785aa1102041d35b125d01f63b8875d051a01e600a802a80d31bcc38a81c280b325245ee405782aa201a019c56307ce02e493f84f9291e05da018c30b045a048a014c05900520a7c16a848105020d9435d8523002e1d14018830d2c46074c18983a28063052c0ba851b03a6167a014c02905aa00c40ba92e480630b5402c8745002e12042cf81d300524b9c079807d006600c402b84a8806300a402c82d50e8a005c240859f03a64b9c03e803300f208fc8c78069029606fc04180312bf5020e0a596210c8d01f6079805105aa120403c823f231e01a43a2801703a6052c04083172bf50166240805880530b54188815926560b5418692ed12ae0c4404d8029299501e6114880a80df0c3418882252c6501b61c5877c80d349ccaa5828f0cca0ae2032c05105b5018e29e802a80b70dc43c4800080b3168c01485a080a700f42cf404fa81a06ca026c54112b9012e3c2817e8053159c02580290a9e28da025c5770aea012a014c5770aea00a4025c563007900a62a2804b031215dc2b8854f0aea154c2b18c3d0e321d8c460885b18e200a44218f950bea408a014c7190a8a153c638876300521414460817b202e212c7db819d0611012e2bb854f0aea158c01e804b0e1e1c64629404b8ac615dc2ba8571012600f434a854f0a9a15cc29d8553036600ac24b899713362fec05686f50a0a226c050404193d6013201fc3eb0055) (ReplayFast.packedGroup 6 0x236c9a3801300a60d7c0168add023630c200aca0b11b5004e00c804d005200540098053009e2bc4af68547117e2e743ca806e809f0054029801313d6013200cc0530042002400c4029802a004c014804d00a615142ad855f00ae361a026c067009d00a6a068a8716f5005601680150052043200ac0530a7a004403388af005a2e4c2ab806b0a9a159c88f401380a6004c0268c6e80272a1c00980530012005400c40139616019c62880130e261222009c05300ce31442498bb1058a004c2444067941601ec0338c6f00f6019c029804d8012013445684ff176200541bd800080df014c00493a9014636b2033c053084a282c00486fb268e218c08d8b9d15e20ddc06b8000803b056c00e836f058a18a43138357101e251a029d40d014d01264d18ed8808b00240004035893e44f492881550a76250a014c54500220b32004c02900e6002404380a3022500261b88073010e028c0d380090eba09a411f874506d20b54a85932b028e023c1c9803700da062403b80350d2601441838049107201142a993891b5a2f742de8bd6808b00840b18053008a01ba024c56303e60972014c0870012028c0184009810e0dc41b480ad00120e9c010866504d208fc3a2808f012100260398087015a02c405180af2a16051c031818d02aa00dc01480090e9222cc456885b23f201242a981630a062ff40338b2e815f0dc41d340ad805a021a04ec2bd246901ce043836900e5021e1b68081a81a00ba03fc38b007501c6240876a809b14f49d44033890200ca01fc07101a600fc5ca804d18aa02fc3a78b4480e3013462a807f007e2e5405f8381000200840408a79069a19740384081870241940d9404d8022013203fc03f172a0db405f404d809a29e403f8155007e2e5405f836d200a22ec45c8081000205b40bd8024809b2d1403f8155007e2e5405f836d26be22ec45c8081009a3022040c03f172a02fc24481cb181101c66218071036501fe008803f172a02fc1b68001070201fc2a980d3007e2e5405f8b4506820234064846880ff01fc74e8c3a80ff034c01f8b95058a02fc8ae853d181100fe0168c55017e00fc03f835f18760fac604407f817e034c08d8b448083157c2408685124e021c04080ba807b00440b3402d81c21c3439287230082004401d8775071200b40b985030006121401e8489268e01fc05a80ad015e04740f6832f0ffe1f8a03fc17326ba0274029403d80761c940088775005a05cc9ae83890e4600a403f803d004901fe1a080cb01aa3f144ab92b700fe4bca04ec31501bd01fe03f81f880bf00442408ae50b3100b601d8389066653e439293d90eea00440208485006e05bc1a0805f005a43440d78ea2805b00b445b8557223d017e1a08f55005a3de2014c3770051010639280e5036500ee0088972805f2c4c015806b1702027402f80e916f200ec5bb85f712be00bc349804114162dd437c80e281d3017c04e803b16ee1be40358b810d1601042578b750056038e29e9402808301ac5c0805f0cee027401d8b770df206cc0208b750abe31fc01581f309221b8ca01855b023a240c25b8f64808301ac5c080410139017e01d8b7700d62e045bd8b7d11524f845bc84810066038c0d9403380be00ca071cb7d115201ac5c08249005500ee5be803b013a1bc40358b81123a17d41a1878d16f618445bc403b80d62e0404e86f10e3600ec5bd865b0cee075c988403b95620274378806b17021a1424083b9054a215c85585f5007501ae008926b16fa22a4071806b16f6000c0088b7d013a1bc40d9872316f22c4c08281670ace4f6438386cc81c7037417f8b7a81c3004493540dd8d2a008491f40b181622bdc0f180b115ee4f3c5f0828d052247ea058c0dd06f602c41b888ff000103762728c7281b72ecc5ee402d805a054a02dc02d00b5036601680f081af00b453640d1805a03e2067c02d027103360168632819700b49e340c7805a2c6a062c02d16a5030e0168b46818300b45fd40bf805a314a05ec02d18e102e60168c3c816f00b45b540b5805a2a42058c02d18e902be0168c6c815b00b464540ab805a2ab2053c02d17ed02960168bde814300b4596409f805a2b4204ec02d16fd02660168bf0812700b462f4083805a30ca03ec02d16790086016802080f7004491f404d802201f4026856100f6483c5be407d805a004417f807d01e2159c44c407d80fa0d6c00887410ace483c8fb8b7d0cc609ba03ec01105fe1d0461d807d172a0e240c7407d892a1bec0fa870d16b101ee17f804d151a1b7403d835b036501ee29d925080c3008c381849300c21c4c162836f0c4a0b141b7949f0eda22b431a918280c3008c249870300fa0044030856126422aac24984c716be169c38e876d0cb62cac44c848880c30b141b7873700f62d4429e93a9116602dc0308b5e80fb008c162836f09261c0c03e85db16d901f6011807b89261c0c55540238046034c041809900fa01ec3a080110ace0d141d04023805a0264069807d00f6024c04180ff1552000c55080110a0a23ec47b8aad0e7a159c3478061223a246c2ab8023120e14ec166409981322af4069807d00f6024c0018083156a141454d80110d9a059a04cc093156a034c03e807b002202642ab8aef120d02660698a9b01262ad408e80830612212401680d300fa01ec0088abf01062284483804d1561))) (q (ReplayFast.packedGroup 5 0x5ec012400b80de011c01440078896029a002c02d000e0d7c0a3837b2a1609a4005801d064e4bac00280b302f205c40b584f503ba099c00780652ad5003e0158055111a012404d80d9009e13042a9804500f62292002c23f06f6001c8c78269003a4bac170834b00160154000805d10261ebc40887bd2a1600144ab803700350016002801f1c9a388c0078e28803b001c170834b06f6002c02a800100ba204c3d7950b02c20b541af823f231e09a404a804302d205c40f0877900360244235401b840602a4045400b86f6001c11f918f07260dec00382690e8a01c40478050800f08fc1bd801b013a01ac003801d0016014a00ec74500720b94433400b80d2009a003c01b003a00cc073800b000e00c45ee400781ce034c01180bd0106001c05b400b80360074019803501ce0294015809f066e02841618a230132039c124800b036500d6019870f00360074073802b22be2b1c08d8b228067015c073837b001201e4000401b86f600b401a805b0036039c060401b80c200d437b800d0c2600340318061150e00d4073801b00660284003802a803718042fa8a8704d2031404982c30cd628140c4804d11824b84036925d01720c7c39381e90be2006c1f2406380c200d437b80e7001a184c2fd809880c300b402bc0e7010900d601a80e7013d00d61bd8055008900ce07380330de21bdc04f40338066039c19b8056806700b4073837b00662b1c02d80a4806700cc33b80e7006a17d42fd8063005602643988505276a06ca026c6d90dbe476201ac6770ab217f2019c02d01ce0dec569805b0109008e06d80c0803b059403587c1009a01ca006c143001a24bc0658075005a008c19b8b1900c20b1400e808d006a22da006c00d116e584c49784250195002e019800a80bf017c005409d813a002a020c041001502c634a816280b71a5402d40398072002a012c025001502be0fc800a815b1dac00540a78a46002a051c29f0015025eaf4800a81231a54aa5408792ce002a03dc695019901de17f800a80e70a2c005407183fa002a037c683001501ae332800a80d30ad400540678902002a010c6bb00150036505808d2c26157c033855b072643e40068021008301046d280970361019e5058839011a032c03a855b00ce01c400580090d79019e213874303fa008202ec00906e5015e195809e80a700b403f404f962e0212026c37b00d1009e1c4802680530044a5d4019801256e200ac0111c0d004e00892c48017002c0098c31005a004c0058c31002a014c5c380111312301c9b1805d0911002e00a801300a600243638b870146002a00ac053091200549a38013180e00642648b868033) (q (ReplayFast.packedGroup 4 0x4c63f86dd0dd61b5c2af85450ec2109c2dd8a87001a1d0c02a8011036a05a40b6800108820342009cc7f0dba0384543838e80230bf400b400d884e1d0c2a285bb00e20102001c00d000e00b400880150002014c00980b7018e030c001836b0156023c03e81210316033a00ac00d005a005403f8007005a004400980c7018a030c0ad85570ace00f40b68fbc801b001c008865b008a0054005801911721e6400681b700790036008804500120e7c1c0800c802b001c00a8a0b000500560088e2d0ac205b4058400f8aae056c24b87130592012c08e8b050ff22124178400b81ba00b40078b9f002200fc00580450702034c2b487f927262d42007c00f005a0202007c03f0022002c004800105ea0e044568a2101a5002e05e868f0022005401e8567007e4f64aee80b6800f00b42b38007001601dc008803b26420e2c147805e800f001c008803b0b1a02b41c5400b800e0044037800b0b1a025a005c007037a002c2b3801100ce1662005c01100ee164cb108020800f159c03b8011001605cc9ae8007001e03cc90e809a801f00440b9800700ee4d7401d835502960e2c14780a30a35001e03b801102e64d7401d8741001e0d541c5828f000e01c2007c077002205cc9ae80870dbe4c8401d800f04aa58cc186800d1f8a255c03380ae801f) (ReplayFast.packedGroup 2 0x140d000e0014042802d000200bc0528003011206cc00780c0800f00440038005000200245f04007800e00b40178003000202240d984c900150026457802a800b00140068009005e00043638058801b0004052800500190046002802e801b00bc0ad802b092a15649d685270c7218bc8a580a08003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36338 : (runProg 6 (evenMask 217) (s36338,get4 s36338 0) p36338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h38 h64 h78 h86 h91 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R (R Z7460 u31 31) u64 64),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),Z4680,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5753 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z6674,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z170 68),Z3803,Z7675,(R u68 Z170 68)⟩,⟨(R Z1154 u31 31),Z5288,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5859,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u117 Z2833 117),Z6941,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4260,Z7810,(R u65 Z431 65)⟩,⟨Z1328,Z5408,Z1328,Z1328⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R u57 Z2955 57),(R Z7162 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4480 u38 38),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5531 u38 38),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u112 Z2489 112),Z6450,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3292,Z7296,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7487 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4714,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),(R Z5777 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z6740,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3861,(R Z7700 u31 31),Z225⟩,⟨Z1179,(R Z5318 u91 91),Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z5962,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2885 u64 64),Z6990,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4308,(R Z7851 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1364 u31 31),(R (R Z5445 u38 38) u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2318,Z6226,Z2318,Z2318⟩,⟨(R u57 Z3015 57),Z7192,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4510 u38 38),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5564,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u112 Z2505 112),(R Z6497 u31 31),(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3353,Z7348,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R Z7587 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5212 u91 91) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1974,Z5802,Z1974,Z1974⟩,⟨(R u117 Z2740 117),(R Z6847 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R Z7722 u64 64),(R u4 Z339 4)⟩,⟨Z1235,Z5339,Z1235,Z1235⟩,⟨Z2155,Z6030,Z2155,Z2155⟩,⟨(R u57 Z2917 57),Z7038,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4356 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5473 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2376 112),Z6305,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7232,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4579 u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R (R Z5668 u38 38) u106 106),Z1736,Z1736⟩,⟨Z2599,Z6542,Z2599,Z2599⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,Z7645,(R u4 Z153 4)⟩,⟨(R u86 Z1118 86),(R (R Z5255 u38 38) u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2023 103),Z5827,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2781 117),Z6913,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4220,(R Z7753 u64 64),(R u68 Z373 68)⟩,⟨Z1288,(R Z5380 u106 106),Z1288,Z1288⟩,⟨Z2220,Z6094,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z7110,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4388,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,(R Z5501 u91 91),Z1496,Z1496⟩,⟨(R u112 Z2430 112),Z6370,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7264 u31 31) u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4612 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1799,(R Z5686 u38 38),Z1799,Z1799⟩,⟨Z2646,Z6606,Z2646,Z2646⟩,⟨Z3505,(R Z7435 u31 31),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,Z7472,(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R (R Z5758 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2683,(R Z6686 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z174 68),Z3827,(R Z7684 u64 64),(R u68 Z174 68)⟩,⟨Z1160,(R Z5300 u124 124),Z1160,Z1160⟩,⟨(R u112 Z2071 112),(R Z5863 u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2843 117),(R Z6945 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4274 u106 106),(R Z7822 u64 64),(R Z461 u14 14)⟩,⟨Z1335,(R Z5412 u124 124),Z1335,Z1335⟩,⟨Z2252,Z6174,Z2252,Z2252⟩,⟨(R u121 Z2981 121),Z7173,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4494 u38 38),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1594,(R (R Z5548 u106 106) u124 124),Z1594,Z1594⟩,⟨(R u112 Z2493 112),Z6456,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7304,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7511 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4719,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5781 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2725 53),(R Z6763 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z3866,(R (R Z7704 u31 31) u64 64),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R u32 Z1190 32),(R Z5323 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2131 u106 106),Z5978,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2898,(R (R Z7008 u31 31) u64 64),Z2898,Z2898⟩⟩,⟨⟨Z546,(R Z4316 u91 91),Z546,Z546⟩,⟨(R u32 Z1395 32),(R (R Z5450 u38 38) u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2322,Z6246,Z2322,Z2322⟩,⟨Z3068,Z7196,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z716 15),(R Z4556 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),Z5575,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6510,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7361 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3718,(R Z7632 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5219 u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2005 103),Z5807,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2745 117),(R Z6883 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3926 u38 38),(R Z7726 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z5357 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,Z6046,Z2191,Z2191⟩,⟨(R u57 Z2922 57),Z7057,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4361 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5480 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u78 Z2384 78),Z6318,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3179 u64 64),Z7238,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4583 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R Z5672 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2606,Z6562,Z2606,Z2606⟩,⟨Z3427,(R Z7414 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3743,Z7649,(R u4 Z157 4)⟩,⟨(R u86 Z1122 86),(R Z5269 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u103 Z2027 103),Z5831,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2785 117),Z6917,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,Z4240,(R Z7767 u64 64),Z387⟩,⟨Z1300,(R Z5387 u124 124),Z1300,Z1300⟩,⟨Z2224,Z6110,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7118,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4406,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,(R Z5505 u91 91),Z1500,Z1500⟩,⟨(R u103 Z2438 103),Z6394,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3242,(R Z7277 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z917,Z4626,Z917,Z917⟩,⟨Z1815,(R Z5696 u38 38),Z1815,Z1815⟩,⟨Z2659,Z6622,Z2659,Z2659⟩,⟨Z3550,Z7440,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3601,Z7477,(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4696,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R Z5763 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2693,(R Z6698 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z186 1),Z3833,Z7689,(R u1 Z186 1)⟩,⟨Z1164,Z5308,Z1164,Z1164⟩,⟨Z2083,(R Z5867 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6972,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4282,(R Z7836 u64 64),(R Z466 u14 14)⟩,⟨Z1339,Z5417,Z1339,Z1339⟩,⟨Z2266,Z6194,Z2266,Z2266⟩,⟨(R u57 Z3001 57),(R Z7179 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4500 u38 38),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5553,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 Z2497 112),Z6474,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3323,Z7333,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7567,(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R Z4726 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1957,(R Z5785 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2729 53),Z6790,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3875,Z7710,(R u78 Z269 78)⟩,⟨(R u86 Z1209 86),(R Z5328 u38 38),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2141,Z5998,Z2141,Z2141⟩,⟨Z2905,Z7028,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4332 u91 91) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1403,(R (R Z5464 u91 91) u106 106),Z1403,Z1403⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨(R Z3075 u64 64),Z7200,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4565 u106 106),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u65 Z1700 65),Z5583,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6521,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z7385,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,Z7637,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1107 86),Z5227,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2010 103),Z5813,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2750 117),Z6901,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4196 u91 91),(R Z7731 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5361 u38 38),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z7072,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4365 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u31 31),(R (R Z5485 u91 91) u124 124),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u78 Z2394 78),Z6334,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3183,Z7245,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z851 65),(R Z4587 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),(R (R Z5677 u38 38) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,(R Z6570 u31 31),Z2610,Z2610⟩,⟨Z3488,Z7426,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R Z7656 u31 31),(R u68 Z162 68)⟩,⟨(R u86 Z1126 86),(R Z5275 u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R (R Z2051 u38 38) u39 39) u48 48),(R Z5835 u124 124),(R (R (R Z2051 u38 38) u39 39) u48 48),(R (R (R Z2051 u38 38) u39 39) u48 48)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6929,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R Z7773 u31 31),(R u65 Z415 65)⟩,⟨Z1310,Z5393,Z1310,Z1310⟩,⟨Z2233,Z6126,Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z7123,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4416,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1513 32),(R (R Z5522 u38 38) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2481 112),Z6410,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3246,Z7284,Z3246,Z3246⟩⟩,⟨⟨Z940,(R Z4638 u124 124),Z940,Z940⟩,⟨(R u4 Z1827 4),(R Z5700 u38 38),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,Z6638,Z2663,Z2663⟩,⟨Z3564,Z7447,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7483,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4706,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R Z5767 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2715,Z6716,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),Z3854,Z7694,(R u65 Z213 65)⟩,⟨Z1169,Z5312,Z1169,Z1169⟩,⟨(R u57 Z2099 57),Z5871,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2880 u64 64),Z6982,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z493,Z4300,Z7843,Z493⟩,⟨Z1349,(R (R Z5428 u91 91) u124 124),Z1349,Z1349⟩,⟨(R u112 Z2275 112),Z6210,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3011 57),Z7186,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4506 u38 38),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1620 32),Z5558,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2501 112),(R Z6490 u64 64),(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3339,Z7341,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z7578,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5198 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,Z5792,Z1968,Z1968⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3879,Z7715,(R u103 Z317 103)⟩,⟨Z1218,Z5334,Z1218,Z1218⟩,⟨Z2149,Z6014,Z2149,Z2149⟩,⟨Z2909,(R Z7033 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z563 4),(R Z4340 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1409,(R (R Z5469 u91 91) u106 106),Z1409,Z1409⟩,⟨Z2347,(R Z6290 u64 64),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7227,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4573 u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1720,(R (R Z5663 u38 38) u106 106),Z1720,Z1720⟩,⟨Z2582,(R Z6530 u64 64),Z2582,Z2582⟩,⟨Z3412,(R Z7394 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3730,Z7641,(R u4 Z144 4)⟩,⟨(R u86 Z1114 86),(R Z5249 u38 38),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2016 103),Z5823,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2754 53),Z6907,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4207 u38 38),(R Z7737 u31 31),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R Z5376 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u121 Z2934 121),(R Z7081 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4374 u38 38),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1473 u31 31),(R (R Z5496 u91 91) u124 124),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u15 Z2417 15),Z6350,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3208,(R Z7256 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z887 u22 22),Z4600,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1788 u39 39),(R Z5682 u38 38),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2634,(R Z6590 u31 31),Z2634,Z2634⟩,⟨Z3495,Z7431,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,Z7664,(R u68 Z166 68)⟩,⟨Z1130,(R Z5282 u124 124),Z1130,Z1130⟩,⟨(R (R Z2056 u38 38) u48 48),Z5855,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u53 Z2810 53),Z6936,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4254 u91 91),(R (R Z7795 u31 31) u64 64),(R u65 Z424 65)⟩,⟨Z1317,Z5403,Z1317,Z1317⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨(R u57 Z2951 57),(R Z7127 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4475 u38 38) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1533,(R Z5527 u38 38),Z1533,Z1533⟩,⟨(R u112 Z2485 112),Z6430,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3259,(R Z7289 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z956,Z4648,Z956,Z956⟩,⟨(R u4 Z1834 4),(R Z5704 u38 38),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z6658,Z2668,Z2668⟩,⟨Z3574,(R Z7455 u31 31),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z7462,(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R Z4682 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5755 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,Z6678,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z3806,(R Z7677 u64 64),(R u68 Z171 68)⟩,⟨Z1156,(R Z5289 u124 124),Z1156,Z1156⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z5860 u124 124),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 Z2834 117),Z6942,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,(R Z4266 u38 38),(R Z7811 u64 64),Z436⟩,⟨Z1329,(R Z5409 u124 124),Z1329,Z1329⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨(R u57 Z2956 57),(R Z7166 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4482 u38 38),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 Z1544 86),(R Z5543 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 Z2490 112),Z6453,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u112 Z3293 112),(R Z7298 u31 31),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7488 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4715,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5778 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R Z6747 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3862,(R Z7701 u31 31),Z228⟩,⟨Z1181,(R Z5319 u91 91),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z5966,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2892,(R Z6991 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z543 u91 91),Z4310,(R Z7852 u64 64),(R Z543 u91 91)⟩,⟨(R Z1366 u31 31),(R (R Z5446 u38 38) u91 91),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2319,(R Z6230 u64 64),Z2319,Z2319⟩,⟨(R u121 Z3036 121),(R Z7193 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4511 u38 38),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5565,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u112 Z2506 112),(R Z6498 u31 31),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3355,Z7349,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3708,(R Z7596 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5213 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z5804 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R Z6850 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,Z7723,(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z5353 u38 38) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2160,Z6034,Z2160,Z2160⟩,⟨(R u57 Z2918 57),Z7042,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4357 u91 91) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5475 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2377 112),Z6306,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7234,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4580 u106 106) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1738 u38 38),(R (R (R Z5669 u38 38) u106 106) u124 124),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2600,Z6550,Z2600,Z2600⟩,⟨Z3420,Z7401,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,Z7646,(R u4 Z154 4)⟩,⟨(R u86 Z1119 86),(R Z5256 u38 38),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2024 103),Z5828,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2782 117),Z6914,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4222,(R Z7758 u64 64),(R u68 Z377 68)⟩,⟨Z1290,(R Z5381 u106 106),Z1290,Z1290⟩,⟨Z2221,(R Z6098 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z7112,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4390,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1497,(R Z5502 u91 91),Z1497,Z1497⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6374,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7267,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),Z4614,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u103 Z1802 103),(R Z5693 u38 38),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2647,Z6610,Z2647,Z2647⟩,⟨Z3506,Z7436,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z7473 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z4688,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),(R Z5759 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2684,Z6690,Z2684,Z2684⟩⟩,⟨⟨Z175,Z3828,(R Z7686 u64 64),Z175⟩,⟨Z1161,Z5301,Z1161,Z1161⟩,⟨Z2072,Z5864,Z2072,Z2072⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6958 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4275 u106 106),Z7827,(R Z462 u14 14)⟩,⟨Z1336,Z5414,Z1336,Z1336⟩,⟨Z2256,Z6178,Z2256,Z2256⟩,⟨(R (R Z2998 u106 106) u124 124),Z7176,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4496 u38 38),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5549 u106 106),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u112 Z2494 112),Z6462,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3317,Z7305,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7521 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4720,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R Z5782 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3868,Z7707,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u32 Z1191 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2137,Z5982,Z2137,Z2137⟩,⟨Z2902,(R Z7015 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4322 u38 38) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,(R (R (R Z5451 u38 38) u91 91) u124 124),Z1396,Z1396⟩,⟨Z2323,Z6254,Z2323,Z2323⟩,⟨Z3072,Z7197,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z718 15),(R Z4557 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1692 65),Z5576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7364 u31 31),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,Z7633,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5220 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2007 103),Z5809,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2747 117),Z6886,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4190,Z7727,(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),(R Z5358 u38 38),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨(R u57 Z2927 57),Z7068,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4362 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R Z5482 u91 91),Z1447,Z1447⟩,⟨(R u112 Z2388 112),Z6322,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3180 u64 64),(R Z7239 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4584 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5674 u38 38),Z1761,Z1761⟩,⟨Z2607,(R Z6565 u64 64),Z2607,Z2607⟩,⟨Z3430,Z7423,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,Z7650,(R u4 Z158 4)⟩,⟨(R u86 Z1123 86),(R Z5271 u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2028 103),(R Z5832 u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6921,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4242 u124 124),(R Z7768 u64 64),(R u1 Z389 1)⟩,⟨Z1302,Z5388,Z1302,Z1302⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7119 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4408,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1501 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2439,(R Z6398 u64 64),Z2439,Z2439⟩,⟨Z3243,Z7280,Z3243,Z3243⟩⟩,⟨⟨Z926,Z4628,Z926,Z926⟩,⟨Z1818,(R Z5697 u38 38),Z1818,Z1818⟩,⟨Z2660,(R Z6626 u64 64),Z2660,Z2660⟩,⟨Z3555,Z7441,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R Z7478 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z4698 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z5764 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,Z6702,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),Z3835,Z7691,(R u65 Z202 65)⟩,⟨Z1165,Z5309,Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z5868,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6973 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4294,(R Z7839 u64 64),(R u78 Z472 78)⟩,⟨Z1340,(R (R Z5419 u38 38) u91 91),Z1340,Z1340⟩,⟨(R Z2267 u48 48),(R Z6198 u31 31),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3002 57),Z7181,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4502 u38 38) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5555,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u112 Z2498 112),Z6478,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3325,(R Z7334 u31 31),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7568,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z4728 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R (R Z5786 u106 106) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2731 53),Z6791,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3876,(R Z7711 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1211 86),(R Z5330 u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2143,Z6002,Z2143,Z2143⟩,⟨Z2906,Z7029,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z557 4),(R Z4334 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1404,(R (R Z5465 u91 91) u106 106),Z1404,Z1404⟩,⟨Z2344,Z6274,Z2344,Z2344⟩,⟨(R Z3077 u64 64),(R Z7201 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4566 u106 106),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u65 Z1703 65),(R Z5584 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6525,Z2560,Z2560⟩,⟨Z3380,(R Z7387 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,Z7638,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),Z5229,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2012 103),(R Z5814 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2751 117),Z6902,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z358,Z4198,(R Z7732 u64 64),Z358⟩,⟨Z1256,(R Z5362 u38 38),Z1256,Z1256⟩,⟨Z2207,(R Z6066 u31 31),Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7076,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,(R Z4366 u91 91),Z595,Z595⟩,⟨(R Z1470 u31 31),(R Z5486 u91 91),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3205,Z7246,Z3205,Z3205⟩⟩,⟨⟨Z859,(R Z4588 u106 106),Z859,Z859⟩,⟨Z1765,(R Z5678 u38 38),Z1765,Z1765⟩,⟨Z2611,(R Z6574 u31 31),Z2611,Z2611⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R Z7657 u31 31),(R u68 Z163 68)⟩,⟨(R u86 Z1127 86),(R Z5276 u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R (R Z2052 u38 38) u39 39) u48 48),(R Z5836 u124 124),(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R Z2052 u38 38) u39 39) u48 48)⟩,⟨Z2806,(R Z6931 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),Z4250,(R Z7791 u31 31),(R u65 Z418 65)⟩,⟨Z1311,(R Z5394 u124 124),Z1311,Z1311⟩,⟨Z2234,Z6130,Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z7124,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4418,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5523 u38 38),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u112 Z2482 112),(R Z6414 u31 31),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3247,(R Z7286 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z941,(R Z4640 u124 124),Z941,Z941⟩,⟨(R u4 Z1828 4),(R Z5701 u38 38),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,Z6642,Z2665,Z2665⟩,⟨Z3566,Z7450,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7484,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4708,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R Z5774 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2716 u124 124),Z6725,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,Z7695,(R u65 Z214 65)⟩,⟨Z1172,(R Z5313 u91 91),Z1172,Z1172⟩,⟨(R u57 Z2100 57),(R Z5872 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R Z6983 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4302 u124 124),(R Z7845 u64 64),(R u15 Z505 15)⟩,⟨Z1350,(R Z5429 u91 91),Z1350,Z1350⟩,⟨(R (R Z2292 u106 106) u124 124),Z6214,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3012 57),(R Z7187 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4507 u38 38),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1623 32),Z5560,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2502 112),(R Z6492 u64 64),(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3341,(R Z7342 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R Z7579 u31 31),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5205 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1971,(R Z5793 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2736 53),(R Z6828 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3880,(R Z7717 u64 64),(R Z328 u79 79)⟩,⟨(R u86 Z1221 86),Z5335,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨Z2910,Z7034,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z564 4),(R Z4346 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1412 32),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2348,Z6294,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7228,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4574 u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1726,(R (R Z5664 u38 38) u106 106),Z1726,Z1726⟩,⟨Z2584,(R Z6531 u64 64),Z2584,Z2584⟩,⟨Z3413,Z7395,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R Z7642 u64 64),(R u4 Z145 4)⟩,⟨(R u86 Z1115 86),(R Z5250 u38 38),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2018 103),Z5824,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2755 53),Z6910,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4208 u38 38),(R (R Z7740 u31 31) u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5377 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6082,Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z7107,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4376 u38 38),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1476,(R Z5497 u91 91),Z1476,Z1476⟩,⟨(R u15 Z2420 15),Z6354,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3209,(R Z7257 u31 31),Z3209,Z3209⟩⟩,⟨⟨Z888,Z4604,Z888,Z888⟩,⟨Z1789,(R Z5683 u38 38),Z1789,Z1789⟩,⟨Z2635,(R Z6594 u31 31),Z2635,Z2635⟩,⟨Z3498,Z7432,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,Z7665,(R u68 Z167 68)⟩,⟨Z1135,Z5283,Z1135,Z1135⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5856,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u53 Z2817 53),Z6938,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4255 u91 91),Z7797,(R u65 Z427 65)⟩,⟨Z1319,Z5404,Z1319,Z1319⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨(R u57 Z2952 57),(R Z7136 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4476 u38 38) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5528 u38 38),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u112 Z2486 112),Z6434,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3260,Z7290,Z3260,Z3260⟩⟩,⟨⟨(R Z964 u91 91),Z4674,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5705 u38 38) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6662,Z2671,Z2671⟩,⟨Z3575,(R Z7456 u31 31),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7465,(R u1 Z9 1)⟩,⟨Z970,(R Z4683 u124 124),Z970,Z970⟩,⟨(R u68 Z1853 68),(R Z5756 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,Z6682,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z172 68),Z3823,(R Z7681 u64 64),(R u68 Z172 68)⟩,⟨Z1157,Z5290,Z1157,Z1157⟩,⟨(R u112 Z2067 112),(R Z5861 u124 124),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6943,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z440,(R Z4268 u38 38),(R Z7814 u64 64),Z440⟩,⟨Z1330,Z5410,Z1330,Z1330⟩,⟨Z2245,(R Z6166 u64 64),Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R Z7169 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4484 u38 38),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1545 78),(R Z5545 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2491 112),Z6454,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u112 Z3298 112),Z7300,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z7490,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4716,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5779 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2723 53),Z6749,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3863,(R Z7702 u31 31),(R (R Z250 u14 14) u38 38)⟩,⟨Z1182,(R Z5321 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5970,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2895,Z6998,Z2895,Z2895⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4312,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1367 u31 31),(R (R Z5448 u38 38) u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2320,Z6234,Z2320,Z2320⟩,⟨(R u121 Z3037 121),Z7194,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4512 u38 38),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6499 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z7350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R Z7602 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5214 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z5805,Z1976,Z1976⟩,⟨(R u117 Z2742 117),Z6871,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,Z7724,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R Z5354 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z6038,Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z7048,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4358 u91 91) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5478 u91 91) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6310,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7235,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4581 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R (R Z5670 u38 38) u106 106),Z1741,Z1741⟩,⟨Z2601,Z6554,Z2601,Z2601⟩,⟨Z3422,Z7411,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,Z7647,(R u4 Z155 4)⟩,⟨(R u86 Z1120 86),(R Z5257 u38 38),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z2025 103),(R Z5829 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6915,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4230,(R Z7762 u64 64),(R u68 Z378 68)⟩,⟨Z1296,Z5382,Z1296,Z1296⟩,⟨Z2222,(R Z6100 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7116,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4398,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1498,(R (R Z5503 u91 91) u124 124),Z1498,Z1498⟩,⟨(R u112 Z2433 112),Z6382,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7269,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z908 86),Z4616,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1805,(R Z5694 u38 38),Z1805,Z1805⟩,⟨Z2648,Z6614,Z2648,Z2648⟩,⟨Z3540,Z7438,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7475,(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z4690,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5760 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2690,Z6694,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z176 1),Z3829,(R Z7687 u64 64),(R u1 Z176 1)⟩,⟨Z1162,Z5302,Z1162,Z1162⟩,⟨(R u112 Z2073 112),Z5865,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2845 117),(R Z6970 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R Z4276 u106 106),(R Z7829 u64 64),Z464⟩,⟨Z1337,(R Z5415 u124 124),Z1337,Z1337⟩,⟨Z2258,Z6186,Z2258,Z2258⟩,⟨Z2999,Z7177,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z697 78),(R Z4497 u38 38),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5550 u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2495 112),Z6466,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3319,(R Z7306 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7530 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4722 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R (R Z5783 u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z6782,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3873,Z7708,(R u78 Z263 78)⟩,⟨(R u32 Z1202 32),(R Z5325 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2138,Z5985,Z2138,Z2138⟩,⟨Z2903,(R Z7021 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4324 u38 38) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R (R Z5452 u38 38) u91 91),Z1398,Z1398⟩,⟨Z2334,(R Z6258 u31 31),Z2334,Z2334⟩,⟨(R Z3073 u64 64),Z7198,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4558 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6517,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7367 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R Z7634 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5223 u38 38),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2008 103),(R Z5811 u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2748 117),Z6890,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4192,Z7728,(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),(R Z5359 u38 38),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2194,Z6054,Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z7070,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4363 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1453,(R Z5483 u91 91),Z1453,Z1453⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6326,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R Z3181 u64 64),Z7241,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4585 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),(R Z5675 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,(R Z6566 u64 64),Z2608,Z2608⟩,⟨Z3460,Z7424,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R Z7651 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1124 86),(R Z5272 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2029 103),Z5833,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2787 117),Z6925,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4244 u124 124),(R Z7769 u31 31),(R u1 Z392 1)⟩,⟨Z1304,Z5391,Z1304,Z1304⟩,⟨Z2228,Z6118,Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7120,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4410 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1504 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u103 Z2441 103),Z6402,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3244,(R Z7282 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z935,Z4634,Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z5698 u38 38),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6630,Z2661,Z2661⟩,⟨Z3559,Z7442,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3603,Z7480,(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4700 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,(R (R Z5765 u106 106) u124 124),Z1865,Z1865⟩,⟨(R Z2713 u124 124),(R Z6705 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,Z7692,(R u65 Z206 65)⟩,⟨Z1166,(R Z5310 u124 124),Z1166,Z1166⟩,⟨(R u57 Z2089 57),(R Z5869 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z6979,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z478 78),Z4296,(R Z7841 u64 64),(R u78 Z478 78)⟩,⟨Z1343,(R (R Z5421 u91 91) u106 106),Z1343,Z1343⟩,⟨(R Z2268 u48 48),Z6202,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3003 57),Z7182,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4504 u38 38) u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1617 32),(R Z5556 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u112 Z2499 112),Z6482,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3331,Z7339,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7576,(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),Z4730,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1962,(R (R Z5787 u106 106) u124 124),Z1962,Z1962⟩,⟨(R u53 Z2732 53),(R Z6792 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3877,Z7713,Z281⟩,⟨(R u86 Z1212 86),Z5331,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨Z2907,(R Z7030 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z560 4),(R Z4336 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R (R Z5467 u91 91) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2345,Z6278,Z2345,Z2345⟩,⟨(R Z3078 u64 64),Z7220,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4567 u106 106),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1706,(R Z5585 u124 124),Z1706,Z1706⟩,⟨Z2576,Z6526,Z2576,Z2576⟩,⟨Z3384,Z7389,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,Z7639,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1110 86),Z5234,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2013 103),(R Z5815 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2752 117),Z6905,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4200,(R Z7735 u31 31),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5373 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z7079,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R Z4367 u91 91),Z599,Z599⟩,⟨(R Z1471 u31 31),(R Z5487 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2413,Z6342,Z2413,Z2413⟩,⟨Z3206,(R Z7247 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z864,Z4592,Z864,Z864⟩,⟨Z1779,(R Z5679 u38 38),Z1779,Z1779⟩,⟨Z2613,(R Z6578 u31 31),Z2613,Z2613⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R Z7658 u31 31),(R u68 Z164 68)⟩,⟨(R u86 Z1128 86),Z5277,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R (R Z2054 u38 38) u39 39) u48 48),Z5837,(R (R (R Z2054 u38 38) u39 39) u48 48),(R (R (R Z2054 u38 38) u39 39) u48 48)⟩,⟨(R u53 Z2807 53),Z6934,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4252,(R (R Z7793 u31 31) u64 64),(R u65 Z421 65)⟩,⟨Z1312,Z5395,Z1312,Z1312⟩,⟨Z2235,(R Z6134 u31 31),Z2235,Z2235⟩,⟨(R u57 Z2949 57),Z7125,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4473 u38 38) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u86 Z1531 86),(R Z5524 u38 38),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 Z2483 112),Z6418,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3256,Z7287,Z3256,Z3256⟩⟩,⟨⟨Z942,Z4644,Z942,Z942⟩,⟨(R u4 Z1831 4),(R (R Z5702 u38 38) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z6646,Z2666,Z2666⟩,⟨Z3570,Z7451,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7485 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4710 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5775 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2717 u124 124),(R Z6730 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R Z7696 u64 64),(R u65 Z218 65)⟩,⟨Z1177,(R (R Z5315 u38 38) u91 91),Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),Z6988,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4303 u124 124),(R Z7847 u64 64),(R u15 Z512 15)⟩,⟨Z1351,(R Z5430 u91 91),Z1351,Z1351⟩,⟨Z2299,Z6218,Z2299,Z2299⟩,⟨(R u57 Z3013 57),Z7190,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4508 u38 38),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5562,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u112 Z2503 112),Z6493,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3351,Z7343,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7580,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5207,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1972,Z5794,Z1972,Z1972⟩,⟨(R u117 Z2737 117),Z6835,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3881,Z7718,Z334⟩,⟨(R u86 Z1224 86),Z5336,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2152,Z6022,Z2152,Z2152⟩,⟨Z2911,(R Z7035 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z566 4),(R Z4352 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,(R (R Z5471 u91 91) u106 106),Z1418,Z1418⟩,⟨Z2354,Z6298,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7229 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4576 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1734 u38 38),(R (R Z5666 u38 38) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2585,(R Z6534 u31 31),Z2585,Z2585⟩,⟨Z3415,(R Z7396 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3733,(R Z7643 u31 31),(R u4 Z147 4)⟩,⟨(R u86 Z1116 86),(R Z5252 u38 38),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2021 103),(R Z5825 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2758 53),Z6911,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4214 u106 106),Z7745,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5378 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z6086,Z2217,Z2217⟩,⟨(R u121 Z2937 121),Z7108,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4382 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,(R Z5498 u91 91),Z1485,Z1485⟩,⟨(R u112 Z2428 112),Z6358,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3211,(R Z7262 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z895 86),Z4608,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1790 u39 39),(R (R Z5684 u38 38) u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2637,(R (R Z6598 u31 31) u64 64),Z2637,Z2637⟩,⟨Z3500,(R Z7433 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3792,(R Z7666 u64 64),(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),Z5286,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2059 103),(R Z5857 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2819 53),Z6939,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4256 u91 91),(R Z7802 u64 64),(R u65 Z428 65)⟩,⟨Z1325,(R Z5405 u124 124),Z1325,Z1325⟩,⟨Z2239,Z6150,Z2239,Z2239⟩,⟨(R u57 Z2953 57),(R Z7139 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4477 u38 38),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 Z1535 86),(R (R Z5529 u38 38) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 Z2487 112),Z6442,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3261,(R Z7291 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z966,Z4676,Z966,Z966⟩,⟨(R u4 Z1837 4),(R (R Z5706 u38 38) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z6666,Z2672,Z2672⟩,⟨Z3577,(R Z7457 u31 31),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,Z7466,(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z4684 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z5757 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,(R Z6685 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z173 68),Z3826,Z7682,(R u68 Z173 68)⟩,⟨Z1158,Z5291,Z1158,Z1158⟩,⟨(R u112 Z2070 112),Z5862,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2836 117),Z6944,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z456,(R Z4273 u106 106),(R Z7817 u64 64),Z456⟩,⟨Z1334,Z5411,Z1334,Z1334⟩,⟨Z2250,Z6170,Z2250,Z2250⟩,⟨(R u121 Z2979 121),(R Z7172 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4490 u38 38),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5547 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 Z2492 112),Z6455,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u112 Z3304 112),Z7301,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7502,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4718,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5780 u106 106) u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2724 53),Z6752,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z3864,(R Z7703 u31 31),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u32 Z1187 32),(R Z5322 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,(R Z7000 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4314 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,(R (R Z5449 u38 38) u91 91),Z1394,Z1394⟩,⟨Z2321,Z6245,Z2321,Z2321⟩,⟨(R u121 Z3039 121),Z7195,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4554 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u1 Z1663 1),(R Z5574 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6502,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,(R Z7352 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7629 u64 64),Z88⟩,⟨(R u117 Z1067 117),(R Z5217 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2004 103),Z5806,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2744 117),(R Z6873 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,Z7725,(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),(R Z5355 u38 38),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z7052 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4360 u91 91) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5479 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u78 Z2383 78),(R Z6314 u31 31),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3158,(R Z7237 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z825 1),(R Z4582 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R (R Z5671 u38 38) u106 106),Z1744,Z1744⟩,⟨Z2602,Z6558,Z2602,Z2602⟩,⟨Z3424,Z7412,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,Z7648,(R u4 Z156 4)⟩,⟨(R u86 Z1121 86),(R Z5268 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2026 103),Z5830,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2784 117),(R Z6916 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4238,(R Z7765 u64 64),(R u68 Z379 68)⟩,⟨Z1299,Z5384,Z1299,Z1299⟩,⟨Z2223,Z6102,Z2223,Z2223⟩,⟨(R u121 Z2942 121),(R Z7117 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4400,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1499,(R Z5504 u91 91),Z1499,Z1499⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6386,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨(R Z3237 u31 31),(R Z7271 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z914,Z4620,Z914,Z914⟩,⟨(R u103 Z1808 103),(R (R Z5695 u38 38) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,Z6618,Z2649,Z2649⟩,⟨Z3547,Z7439,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z7476,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z5762 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2692,(R Z6697 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z180 1),Z3830,(R Z7688 u31 31),(R u1 Z180 1)⟩,⟨Z1163,(R Z5304 u124 124),Z1163,Z1163⟩,⟨(R u112 Z2076 112),(R Z5866 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6971,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4280,(R Z7832 u64 64),(R Z465 u14 14)⟩,⟨Z1338,(R Z5416 u124 124),Z1338,Z1338⟩,⟨(R Z2264 u48 48),Z6190,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3000 57),Z7178,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4498 u38 38),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5551,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u112 Z2496 112),Z6470,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3321,Z7332,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7563 u64 64),(R u65 Z31 65)⟩,⟨Z1023,(R Z4724 u124 124),Z1023,Z1023⟩,⟨Z1951,(R Z5784 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2728 53),Z6787,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3874,Z7709,(R u86 (R u78 Z268 78) 86)⟩,⟨(R Z1205 u22 22),(R Z5326 u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2140,Z5986,Z2140,Z2140⟩,⟨Z2904,(R Z7026 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4330 u91 91) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),(R (R Z5453 u38 38) u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,⟨(R Z3074 u64 64),Z7199,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4560 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1698 65),Z5582,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6518,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,Z7380,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3724,Z7635,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5225 u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2009 103),Z5812,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2749 117),(R Z6900 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4194 u91 91),(R Z7729 u64 64),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z5360 u38 38) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z7071,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4364 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1464,(R Z5484 u91 91),Z1464,Z1464⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6330,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R Z3182 u64 64),Z7243,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4586 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R Z5676 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2609,(R Z6568 u64 64),Z2609,Z2609⟩,⟨Z3465,(R Z7425 u31 31),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R Z7655 u31 31),(R u68 Z161 68)⟩,⟨(R u86 Z1125 86),(R (R Z5274 u106 106) u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2030,Z5834,Z2030,Z2030⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6926,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4246,(R Z7771 u31 31),(R u1 Z398 1)⟩,⟨Z1305,Z5392,Z1305,Z1305⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨Z2946,Z7122,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z682 78),Z4414,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1507,(R Z5508 u91 91),Z1507,Z1507⟩,⟨(R u103 Z2444 103),Z6406,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3245,Z7283,Z3245,Z3245⟩⟩,⟨⟨Z938,Z4636,Z938,Z938⟩,⟨(R u4 Z1825 4),(R (R Z5699 u38 38) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6634,Z2662,Z2662⟩,⟨Z3563,(R Z7443 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4704,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R Z5766 u106 106),Z1871,Z1871⟩,⟨(R Z2714 u124 124),(R Z6710 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,Z7693,(R u65 Z212 65)⟩,⟨Z1167,(R Z5311 u124 124),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R Z5870 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z6981 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z490 u106 106),Z4298,(R Z7842 u64 64),(R Z490 u106 106)⟩,⟨Z1344,(R Z5423 u91 91),Z1344,Z1344⟩,⟨(R u112 Z2273 112),Z6206,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3010 57),Z7185,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4505 u38 38),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1618 32),Z5557,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2500 112),Z6486,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3337,Z7340,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R Z7577 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z4732,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z5788 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2734 53),Z6819,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3878,Z7714,(R Z304 u39 39)⟩,⟨Z1215,Z5332,Z1215,Z1215⟩,⟨Z2147,Z6010,Z2147,Z2147⟩,⟨Z2908,Z7031,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),(R Z4338 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R (R Z5468 u91 91) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2346,Z6286,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7224,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,(R Z4568 u106 106),Z758,Z758⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2581,(R Z6529 u64 64),Z2581,Z2581⟩,⟨Z3393,(R Z7391 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,Z7640,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1113 86),(R (R Z5248 u38 38) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2014 103),Z5816,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2753,Z6906,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R Z4206 u38 38),(R Z7736 u31 31),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R Z5374 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7080,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4368 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1472,(R Z5494 u91 91),Z1472,Z1472⟩,⟨(R u15 Z2414 15),(R Z6346 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3207,Z7254,Z3207,Z3207⟩⟩,⟨⟨(R Z885 u22 22),Z4599,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1787 u39 39),(R Z5681 u38 38),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2623,(R Z6582 u31 31),Z2623,Z2623⟩,⟨Z3493,Z7430,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R (R Z7659 u31 31) u64 64),(R u68 Z165 68)⟩,⟨Z1129,Z5281,Z1129,Z1129⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z5854 u124 124),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u53 Z2808 53),Z6935,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4253 u91 91),(R Z7794 u31 31),(R u65 Z422 65)⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,⟨(R u57 Z2950 57),Z7126,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4474 u38 38) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),(R Z5526 u38 38),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2484 112),Z6422,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3258,Z7288,Z3258,Z3258⟩⟩,⟨⟨Z944,Z4646,Z944,Z944⟩,⟨(R u4 Z1833 4),(R Z5703 u38 38),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6654,Z2667,Z2667⟩,⟨Z3572,(R Z7452 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7486,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z4712 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2718 u124 124),Z6736,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R Z7699 u31 31),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z5317 u91 91) u106 106),Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z5958,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2884 u64 64),Z6989,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z517,Z4306,(R Z7850 u64 64),Z517⟩,⟨(R Z1363 u31 31),(R (R (R Z5444 u38 38) u91 91) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2316,Z6222,Z2316,Z2316⟩,⟨(R u57 Z3014 57),Z7191,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4509 u38 38),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5563 u124 124),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u112 Z2504 112),Z6494,(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3352,(R Z7344 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,Z7586,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5210 u38 38) u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z6837,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,Z7721,(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),Z5338,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2154,(R Z6026 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2914 57),(R Z7036 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4354 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5472 u91 91) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u48 48),Z6302,(R (R (R Z2374 u14 14) u38 38) u48 48),(R (R (R Z2374 u14 14) u38 38) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7230,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4578 u106 106) u124 124),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1735 u38 38),(R (R Z5667 u38 38) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2598,Z6538,Z2598,Z2598⟩,⟨Z3417,(R Z7397 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,Z7644,(R u4 Z152 4)⟩,⟨(R u86 Z1117 86),(R Z5254 u38 38),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2022 103),Z5826,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2780 117),Z6912,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4216 u106 106),(R Z7747 u64 64),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R (R Z5379 u106 106) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2219,Z6090,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z7109 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4386,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1495,(R (R Z5500 u91 91) u124 124),Z1495,Z1495⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6362,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R Z3232 u64 64),(R Z7263 u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4610 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u103 Z1796 103),(R Z5685 u38 38),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩,⟨Z3503,Z7434,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R Z7672 u64 64),(R u68 Z169 68)⟩,⟨(R Z1153 u31 31),Z5287,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5858,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u53 Z2821 53),Z6940,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4258,(R Z7807 u64 64),(R u65 Z430 65)⟩,⟨Z1326,Z5407,Z1326,Z1326⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨(R u57 Z2954 57),Z7160,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4479 u38 38),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),(R Z5530 u38 38),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2488 112),(R Z6446 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3263,(R Z7292 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z967 u91 91),Z4678,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5707 u38 38),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2674,(R Z6670 u64 64),Z2674,Z2674⟩,⟨Z3579,(R Z7458 u31 31),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36338 ok36338)
