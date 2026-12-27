import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s19430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961684070444) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1044959919126413348) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 999913479639531588) (lf 14027432081) (lf 14027432081)) (lf 8389501021)) (node (node (lf 13624270987) (lf 1026916380874407982) (lf 13624270987) (lf 13624270987)) (node (lf 3825639445) (lf 6789122472035066576908) (lf 3825639445) (lf 3825639445)) (lf 120410684874907) (lf 3506491)) (node (node (lf 3691175955) (lf 113258019848270) (lf 3691175955) (lf 3691175955)) (node (lf 3825606689) (lf 8117360107336654782484) (lf 3825606689) (lf 3825606689)) (lf 135805189808295) (lf 3375485)) (node (node (lf 270361) (lf 1022431474152505358) (lf 270361) (lf 270361)) (node (lf 6107521091) (lf 855780696961450016) (lf 6107521091) (lf 6107521091)) (lf 16040911055) (lf 102263507877946))) (node (node (node (lf 1335435) (lf 927843783054671916) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 122057602654256) (lf 1433647) (lf 1433647)) (lf 48933972254741) (lf 3178761)) (node (node (lf 783705509597364358) (lf 981883683135504436) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11437512781245968695318) (lf 999880490666328078) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1810637) (lf 3244369)) (node (node (lf 5972893717) (lf 8322416724) (lf 5972893717) (lf 5972893717)) (node (lf 125907840311491) (lf 7969714098252183502870) (lf 125907840311491) (lf 125907840311491)) (lf 15638257833) (lf 95666571690028)) (node (node (lf 99517145063587) (lf 1022438071625023508) (lf 99517145063587) (lf 99517145063587)) (node (lf 51132458639373) (lf 999906880153747488) (lf 51132458639373) (lf 51132458639373)) (lf 2007219) (lf 113258758373454))) (node (node (node (lf 188423) (lf 1026933971449659436) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1022435875822960708) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 3195157)) (node (node (lf 10805715087) (lf 1035927978175676470) (lf 10805715087) (lf 10805715087)) (node (lf 101717107974297) (lf 7231844330904412749838) (lf 101717107974297) (lf 101717107974297)) (lf 14832771233) (lf 3490139)) (node (node (lf 6107389979) (lf 1035953266943115364) (lf 6107389979) (lf 6107389979)) (node (lf 127007083520195) (lf 972881983183716374) (lf 127007083520195) (lf 127007083520195)) (lf 1941675) (lf 7516553221)) (node (node (lf 88859811120682653817520134) (lf 1022405086678351898) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 8560118003799113007142) (lf 44535523106831) (lf 44535523106831)) (lf 2007269) (lf 117656804900950))) (node (node (node (lf 1253509) (lf 125352647884844) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 1044959922616074328) (lf 3959873587) (lf 3959873587)) (lf 1777879) (lf 3211559)) (node (node (lf 10403111059) (lf 102262903799866) (lf 10403111059) (lf 10403111059)) (node (lf 1024059) (lf 122058542530574) (lf 1024059) (lf 1024059)) (lf 107598678076773038304280644) (lf 3391851)) (node (node (lf 14832378005) (lf 1022425976460066828) (lf 14832378005) (lf 14832378005)) (node (lf 5973352521) (lf 8117288053041151606810) (lf 5973352521) (lf 5973352521)) (lf 7315693613) (lf 918833289090400308)) (node (node (lf 3288670245) (lf 1022424878290599968) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 999906881227489328) (lf 62127843434573) (lf 62127843434573)) (lf 2023641) (lf 126452897923174)))) (node (node (node (node (lf 286731) (lf 837769590141796396) (lf 286731) (lf 286731)) (node (lf 3020251147) (lf 1022425978204897318) (lf 3020251147) (lf 3020251147)) (node (lf 6107603027) (lf 999920076709396548) (lf 6107603027) (lf 6107603027)) (lf 210015244730486)) (node (node (lf 9887797105876965343236) (lf 7600896326860307644468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99517816152213) (lf 855774098549407756) (lf 99517816152213) (lf 99517816152213)) (lf 9224362949183415074970) (lf 3522881)) (node (node (lf 118209782161559) (lf 1026933973060452430) (lf 118209782161559) (lf 118209782161559)) (node (lf 97322144410151951708749891) (lf 855768601662275606) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 9076870067985174806694) (lf 3473789)) (node (node (lf 1335331) (lf 138003608616974) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 855785095008026656) (lf 14698520779) (lf 14698520779)) (lf 62129454063665) (lf 963882479503720524))) (node (node (node (lf 1597603) (lf 1026922976333217836) (lf 1597603) (lf 1597603)) (node (lf 11142328842871013457934) (lf 1022431476971077688) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 102762974726246480931749908) (lf 3293449)) (node (node (lf 1187857) (lf 98964368916532) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 7305586271203111387150) (lf 105015777091751) (lf 105015777091751)) (lf 122610245099727) (lf 3490133)) (node (node (lf 10268893333) (lf 8486529212276024311894) (lf 10268893333) (lf 10268893333)) (node (lf 1026930679425286276) (lf 7305658333195195957270) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909421) (lf 102258474057733)) (node (node (lf 810740302977712260) (lf 1022405086409916438) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301381) (lf 8117540257918819696672) (lf 121510062301381) (lf 121510062301381)) (lf 2056419) (lf 125353386082388))) (node (node (node (lf 1237127) (lf 119852807913516) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 1022431477910601798) (lf 7583703087) (lf 7583703087)) (lf 135804653068439) (lf 3326229)) (node (node (lf 14026940557) (lf 7896125300132025040954) (lf 14026940557) (lf 14026940557)) (node (lf 833265998702641304) (lf 999887087736193038) (lf 833265998702641304) (lf 833265998702641304)) (lf 1777825) (lf 3318163)) (node (node (lf 14698111115) (lf 126452293927014) (lf 14698111115) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 7674728322658879438870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859787) (lf 8926494764)) (node (node (lf 127005338427555) (lf 124807321698330) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858300615) (lf 7674674293757002055728) (lf 114912858300615) (lf 114912858300615)) (lf 8523800663) (lf 119855828041818))) (node (node (node (lf 1384601) (lf 8322416684) (lf 1384601) (lf 1384601)) (node (lf 3959840787) (lf 6493893502061884063756) (lf 3959840787) (lf 3959840787)) (lf 1777817) (lf 3457325)) (node (node (lf 14161240211) (lf 112157702914124) (lf 14161240211) (lf 14161240211)) (node (lf 434221) (lf 999917874062229518) (lf 434221) (lf 434221)) (lf 128108474179749) (lf 3375473)) (node (node (lf 120957017735316) (lf 124809469067276) (lf 120957017735316) (lf 120957017735316)) (node (lf 14027399367) (lf 8117360110635189665818) (lf 14027399367) (lf 14027399367)) (lf 15906676941) (lf 98964368424965)) (node (node (lf 7046832169) (lf 1022438072430329888) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418129) (lf 8560262124484747264048) (lf 62127843418129) (lf 62127843418129)) (lf 1908953) (lf 8456732677)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870381587218476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 1022418282294476848) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 8560262136579375169606) (lf 14430134467) (lf 14430134467)) (lf 3195139)) (node (node (lf 13758472331) (lf 918833288352202804) (lf 13758472331) (lf 13758472331)) (node (lf 1098979476296319124) (lf 7674638245168773726220) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 68725718605909) (lf 3342661)) (node (node (lf 963870386017198214) (lf 1026938369496236116) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13624729795) (lf 8117261029244364079126) (lf 13624729795) (lf 13624729795)) (lf 62129454243913) (lf 3383707)) (node (node (lf 11476967587) (lf 1022405086275698708) (lf 11476967587) (lf 11476967587)) (node (lf 13893197963) (lf 999900283083882528) (lf 13893197963) (lf 13893197963)) (lf 958547) (lf 112159246745676))) (node (node (node (lf 303109) (lf 102263037575212) (lf 303109) (lf 303109)) (node (lf 105015240155303) (lf 124809066823768) (lf 105015240155303) (lf 105015240155303)) (lf 12618104419557713788950) (lf 3244301)) (node (node (lf 5435957263) (lf 7896125297933001785398) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925158) (lf 855768601125404686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967054545) (lf 3178841)) (node (node (lf 12416393365) (lf 8486529214475047567450) (lf 12416393365) (lf 12416393365)) (node (lf 56630687899719) (lf 7969786155846221561878) (lf 56630687899719) (lf 56630687899719)) (lf 909387) (lf 5637505029)) (node (node (lf 1368103) (lf 104463671779350) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 7969786163542802956324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1728691) (lf 9060712532))) (node (node (node (lf 598033) (lf 8456405036) (lf 598033) (lf 598033)) (node (lf 91882494582086001678942224) (lf 138003609075782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9076770979996205891734) (lf 3359007)) (node (node (lf 1204243) (lf 8412643141396086767674) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 8117360104038119899150) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3424613)) (node (node (lf 981886983751221386) (lf 1022399588180606988) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1646665) (lf 8117504223624242528278) (lf 1646665) (lf 1646665)) (lf 9224444023323630321834) (lf 810743599498428462)) (node (node (lf 8486285992611741450374) (lf 1022435873004388378) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945487) (lf 8560118009296671146032) (lf 122609573945487) (lf 122609573945487)) (lf 7986667575) (lf 119855828156506))) (node (node (node (lf 1138699) (lf 837765196524503086) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 5903624713299868942348) (lf 12148170899) (lf 12148170899)) (lf 12765696388745191309338) (lf 3522863)) (node (node (lf 10182981044251920580612) (lf 963882478765523020) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015844192430) (lf 7969669061156398088212) (lf 105015844192430) (lf 105015844192430)) (lf 9003074083391570215076) (lf 3482023)) (node (node (lf 2214813711) (lf 1022401787338113038) (lf 2214813711) (lf 2214813711)) (node (lf 14564270277) (lf 7674737332057157451802) (lf 14564270277) (lf 14564270277)) (lf 7584211023) (lf 100064618512438)) (node (node (lf 12416524455) (lf 1022413883442593828) (lf 12416524455) (lf 12416524455)) (node (lf 12396716465226540220432) (lf 122059079794758) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1108019664322756792) (lf 837765192095219756)))) (node (node (node (node (lf 1204359) (lf 100063074762796) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1022431476434206768) (lf 26941055082509) (lf 26941055082509)) (node (lf 981902380672499858) (lf 999920077514702928) (lf 981902380672499858) (lf 981902380672499858)) (lf 3482023)) (node (node (lf 3154255887) (lf 1026919677798547508) (lf 3154255887) (lf 3154255887)) (node (lf 31339772698647) (lf 999906878811570188) (lf 31339772698647) (lf 31339772698647)) (lf 1567320846287667276) (lf 3457359)) (node (node (lf 3825410071) (lf 119855089664084) (lf 3825410071) (lf 3825410071)) (node (lf 55531042086981) (lf 855771900197208086) (lf 55531042086981) (lf 55531042086981)) (lf 13282128667113555558440) (lf 3506559)) (node (node (lf 55528894341157) (lf 1022424877485293588) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140427) (lf 972881983854805024) (lf 51132727140427) (lf 51132727140427)) (lf 811091) (lf 1035941173053407310))) (node (node (node (lf 1351813) (lf 1026932871938015276) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 127558584090728) (lf 105015105872015) (lf 105015105872015)) (lf 122610110881991) (lf 3162383)) (node (node (lf 3288604689) (lf 100063880314934) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 8117261024846317568014) (lf 1515577) (lf 1515577)) (lf 14966988961) (lf 3342681)) (node (node (lf 7969822190145161576596) (lf 1035947769384976474) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98531217785703672605851654) (lf 7969822184643240591382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133264657432618) (lf 119855827861548)) (node (node (lf 56628003266595) (lf 1022435872735952918) (lf 56628003266595) (lf 56628003266595)) (node (lf 8707854107422429315212) (lf 6789194543922755797030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566517) (lf 1035945571099918422))) (node (node (node (lf 1187975) (lf 1035947767908483116) (lf 1187975) (lf 1187975)) (node (lf 97318457376912) (lf 124809469624400) (lf 97318457376912) (lf 97318457376912)) (lf 48934106603545) (lf 3195173)) (node (node (lf 10134659219) (lf 963872583160873018) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 882809990099271694) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1859779) (lf 3457383)) (node (node (lf 10403094669) (lf 1022413881831981068) (lf 10403094669) (lf 10403094669)) (node (lf 7047028807) (lf 855771900465643546) (lf 7047028807) (lf 7047028807)) (lf 7584194637) (lf 981880385338818606)) (node (node (lf 2751782949) (lf 1022413883174158368) (lf 2751782949) (lf 2751782949)) (node (lf 8781587041621250719886) (lf 122058542809136) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577781975) (lf 125352647884807))) (node (node (node (lf 9597722763) (lf 927837189206294574) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 7674521151578461880332) (lf 12550824083) (lf 12550824083)) (lf 121510733439179) (lf 3522871)) (node (node (lf 810731505810817156) (lf 1035940072803582028) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819284142) (lf 8117288049742616723476) (lf 12819284142) (lf 12819284142)) (lf 108203214782563847118798886) (lf 3252619)) (node (node (lf 157232310468622) (lf 792711606386950158) (lf 157232310468622) (lf 157232310468622)) (node (lf 1663051) (lf 855774099891585056) (lf 1663051) (lf 1663051)) (lf 7449927727) (lf 102263641767994)) (node (node (lf 15637749925) (lf 1022431475628900388) (lf 15637749925) (lf 15637749925)) (node (lf 114912858316945) (lf 122060556189788) (lf 114912858316945) (lf 114912858316945)) (lf 1007675) (lf 95665967710252))))) (node (node (node (node (node (lf 90119) (lf 981883680853491756) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 1022413883576811558) (lf 3154485291) (lf 3154485291)) (node (lf 941365585509941392) (lf 8560226106682844512324) (lf 941365585509941392) (lf 941365585509941392)) (lf 14020088513050675347548)) (node (node (lf 13624369291) (lf 95665834033198) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 855771899526119436) (lf 31339638464533) (lf 31339638464533)) (lf 9224371956933029675210) (lf 3522875)) (node (node (lf 5838659603) (lf 963883578277150798) (lf 5838659603) (lf 5838659603)) (node (lf 175925618933792) (lf 122058542579732) (lf 175925618933792) (lf 175925618933792)) (lf 9076870068535266394310) (lf 3391869)) (node (node (lf 270353) (lf 1022435872199081998) (lf 270353) (lf 270353)) (node (lf 6107521035) (lf 7674638256163890004000) (lf 6107521035) (lf 6107521035)) (lf 16040911023) (lf 102262903357447))) (node (node (node (lf 1597579) (lf 102260219002924) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 124809469362224) (lf 26941189316623) (lf 26941189316623)) (lf 64327403610133) (lf 3211529)) (node (node (lf 927820697673220230) (lf 8486529193584326639668) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512781245968597014) (lf 6493929531958414721038) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 14967070935) (lf 3342673)) (node (node (lf 3825475609) (lf 8456732756) (lf 3825475609) (lf 3825475609)) (node (lf 125907840344261) (lf 8117288050842128351254) (lf 125907840344261) (lf 125907840344261)) (lf 15638241481) (lf 98964972404780)) (node (node (lf 125905424130211) (lf 124809469132820) (lf 125905424130211) (lf 125905424130211)) (node (lf 100344827885064449117683724) (lf 999907979665391648) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023651) (lf 113258758389838))) (node (node (node (lf 319495) (lf 1035941170838618156) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 1022438074846249028) (lf 3288719405) (lf 3288719405)) (lf 122609976631447) (lf 3227925)) (node (node (lf 11879456911) (lf 100063880544310) (lf 11879456911) (lf 11879456911)) (node (lf 12416639157) (lf 7305631307199385174030) (lf 12416639157) (lf 12416639157)) (lf 1810593) (lf 3539291)) (node (node (lf 12550627475) (lf 125352647983204) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 990896381693231126) (lf 118211393167559) (lf 118211393167559)) (lf 1958115) (lf 7516553223)) (node (node (lf 88859811120685952419553286) (lf 1022407285701640218) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12322920481182758551622) (lf 122058542727206) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2007221) (lf 1026940570734198874))) (node (node (node (lf 1253521) (lf 125352782102572) (lf 1253521) (lf 1253521)) (node (lf 3691405347) (lf 1044959922884509788) (lf 3691405347) (lf 3691405347)) (lf 14564384969) (lf 3309863)) (node (node (lf 12013723795) (lf 102263038115898) (lf 12013723795) (lf 12013723795)) (node (lf 3959857197) (lf 1044939576684904462) (lf 3959857197) (lf 3959857197)) (lf 107598678076773038304280612) (lf 3457387)) (node (node (lf 14832377997) (lf 1022431474018287628) (lf 14832377997) (lf 14832377997)) (node (lf 7047094345) (lf 999887088541499418) (lf 7047094345) (lf 7047094345)) (lf 8389501005) (lf 98965106884660)) (node (node (lf 3825541157) (lf 1022425977802244128) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434569) (lf 8117504237917893689392) (lf 62127843434569) (lf 62127843434569)) (lf 2023609) (lf 8322416645)))) (node (node (node (node (lf 548875) (lf 918834384642424876) (lf 548875) (lf 548875)) (node (lf 3154468899) (lf 1022431475763118118) (lf 3154468899) (lf 3154468899)) (node (lf 6107619411) (lf 7969930297422576746566) (lf 6107619411) (lf 6107619411)) (lf 210015244730478)) (node (node (lf 81000834017446539126980612) (lf 837768492375031860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 6789194529629104635916) (lf 101716973625493) (lf 101716973625493)) (lf 9224371956382669815962) (lf 3547567)) (node (node (lf 819738705199775878) (lf 1035941172315209806) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 13356277955) (lf 7231817313704694988822) (lf 13356277955) (lf 13356277955)) (lf 1908841) (lf 3506557)) (node (node (lf 2617548835) (lf 1044959917650018318) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 7674674284960909033504) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992432) (lf 981896878013235276))) (node (node (node (lf 7158066364012550996100) (lf 1035930175722176556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013425166) (lf 124807724646468) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 1761367) (lf 3326217)) (node (node (lf 1140973581) (lf 98964503232564) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091735) (lf 7674521152677973508110) (lf 105015777091735) (lf 105015777091735)) (lf 122610177982670) (lf 3424599)) (node (node (lf 10805780631) (lf 1026938371106963542) (lf 10805780631) (lf 10805780631)) (node (lf 1026932878448541828) (lf 855780696290361366) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 893027) (lf 102263507337260)) (node (node (lf 1026913085091496068) (lf 1022407285433204758) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323589) (lf 999920074293477408) (lf 130306155323589) (lf 130306155323589)) (lf 2056403) (lf 126452897726548))) (node (node (node (lf 1368199) (lf 125351037141036) (lf 1368199) (lf 1368199)) (node (lf 7583703085) (lf 1022435875957178438) (lf 7583703085) (lf 7583703085)) (lf 9076798002144061571270) (lf 3162391)) (node (node (lf 11879587985) (lf 918836586081779770) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 855780695753490446) (lf 1531963) (lf 1531963)) (lf 1712289) (lf 3514795)) (node (node (lf 14698373275) (lf 8456732784) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 8117450180428713984022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859755) (lf 8321859591)) (node (node (lf 127005875298467) (lf 1022424877887946778) (lf 127005875298467) (lf 127005875298467)) (node (lf 122609573945543) (lf 7969822198936891752496) (lf 122609573945543) (lf 122609573945543)) (lf 8523800631) (lf 119855089664005))) (node (node (node (lf 1646745) (lf 8456634412) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 855762003921321996) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 112158508220492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024053) (lf 999920073085517838) (lf 1024053) (lf 1024053)) (lf 9003074085041039229124) (lf 3408241)) (node (node (lf 120957017735308) (lf 1044959917515800588) (lf 120957017735308) (lf 120957017735308)) (node (lf 14564270279) (lf 855785094605373466) (lf 14564270279) (lf 14564270279)) (lf 15906668748) (lf 98964972994612)) (node (node (lf 7046897705) (lf 124809469231136) (lf 7046897705) (lf 7046897705)) (node (lf 12396716465226540220488) (lf 999920075367219248) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1908921) (lf 8926511228)))) (node (node (node (node (lf 1138821) (lf 981884780365135916) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 138001461411888) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 999920076843614278) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 13758505101) (lf 8486430114392524308532) (lf 13758505101) (lf 13758505101)) (node (lf 9002839869819446395028) (lf 8117360102938608271372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 68725718605901) (lf 3162439)) (node (node (lf 963870385950048390) (lf 117655261069396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161600707) (lf 999883789738131478) (lf 14161600707) (lf 14161600707)) (lf 62129454243881) (lf 3408255)) (node (node (lf 12013838499) (lf 1022407285298987028) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 882809991307231264) (lf 14698504387) (lf 14698504387)) (lf 974947) (lf 113258758045774))) (node (node (node (lf 565253) (lf 112155823800364) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 124809335259228) (lf 97318524477583) (lf 97318524477583)) (lf 12618104419007622332438) (lf 3260685)) (node (node (lf 2214731789) (lf 918834387863830582) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 7231817309306648477710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827033) (lf 3211609)) (node (node (lf 14563877013) (lf 1026940569324912730) (lf 14563877013) (lf 14563877013)) (node (lf 56630687883331) (lf 8117360108436166410262) (lf 56630687883331) (lf 56630687883331)) (lf 909355) (lf 9060384812)) (node (node (lf 25841275035683) (lf 1022424877619511318) (lf 25841275035683) (lf 25841275035683)) (node (lf 8117504253868195217548) (lf 8117360116132747804708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224480056518695862450) (lf 9060728916))) (node (node (node (lf 598041) (lf 1026938369496236076) (lf 598041) (lf 598041)) (node (lf 97318457376912) (lf 1044959921408114758) (lf 97318457376912) (lf 97318457376912)) (lf 9076798002144061472918) (lf 3490079)) (node (node (lf 1543675923) (lf 927843786141843514) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078634) (lf 999895883829346318) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 811075) (lf 3457381)) (node (node (lf 10805797013) (lf 1022401787203895308) (lf 10805797013) (lf 10805797013)) (node (lf 4899528773) (lf 999913476552523798) (lf 4899528773) (lf 4899528773)) (lf 1941613) (lf 819750798753185838)) (node (node (lf 8486322021408760414342) (lf 1044959918455324698) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122609439662223) (lf 936853187909517360) (lf 122609439662223) (lf 122609439662223)) (lf 2023655) (lf 1035953265466703877))) (node (node (node (lf 1006739467) (lf 7896125293534955274286) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 7674512144379207122956) (lf 12550856883) (lf 12550856883)) (lf 104576584816600607743361050) (lf 3309873)) (node (node (lf 10182981059645284720644) (lf 981896876469731404) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015844192430) (lf 855771900062990356) (lf 105015844192430) (lf 105015844192430)) (lf 1892455) (lf 3391859)) (node (node (lf 2214780943) (lf 1022405085873045518) (lf 2214780943) (lf 2214780943)) (node (lf 15638012101) (lf 8117504225823265783834) (lf 15638012101) (lf 15638012101)) (lf 7584210991) (lf 981884783385329718)) (node (node (lf 15637749927) (lf 124807321780260) (lf 15637749927) (lf 15637749927)) (node (lf 12396716465226540187664) (lf 122059750883408) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1024123) (lf 918829986595848236)))) (node (node (node (node (lf 1335431) (lf 100063880069164) (lf 1335431) (lf 1335431)) (node (lf 3288702989) (lf 1022435874480783408) (lf 3288702989) (lf 3288702989)) (lf 51133264076869) (lf 3514795)) (node (node (lf 5301985295) (lf 98963563380788) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 999913475881435148) (lf 30239992635415) (lf 30239992635415)) (lf 14832853197) (lf 3490127)) (node (node (lf 5972893719) (lf 119855223881812) (lf 5972893719) (lf 5972893719)) (node (lf 97926090784102505085681668) (lf 7231844335302459260950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13282160193960214593576) (lf 3539327)) (node (node (lf 88253503491431971867082756) (lf 1022425976996937748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140421) (lf 990896382364319776) (lf 51132727140421) (lf 51132727140421)) (lf 111830139851395718072385586) (lf 113258624057422))) (node (node (node (lf 1613957) (lf 112157702848556) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 138004280098920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135804653084887) (lf 3211535)) (node (node (lf 5436088337) (lf 963870384137617462) (lf 5436088337) (lf 5436088337)) (node (lf 3825655861) (lf 999883789201260558) (lf 3825655861) (lf 3825655861)) (lf 1826977) (lf 3359067)) (node (node (lf 1269787) (lf 119855089844314) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 8117396137233185439766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958125) (lf 125353386082348)) (node (node (lf 56628540203047) (lf 1022438071759241238) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898083468) (lf 7969786164642314584102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852564565) (lf 117656804786262))) (node (node (node (lf 1253511) (lf 119855089664044) (lf 1253511) (lf 1253511)) (node (lf 11879645328) (lf 1044959922079203408) (lf 11879645328) (lf 11879645328)) (lf 12691760790363645214744) (lf 3227941)) (node (node (lf 10403094675) (lf 981886981670387770) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 936853185627815950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859747) (lf 3260777)) (node (node (lf 14832328853) (lf 1022418279878557708) (lf 14832328853) (lf 14832328853)) (node (lf 5436416069) (lf 7231844337501482516506) (lf 5436416069) (lf 5436416069)) (lf 7584194605) (lf 95666572230702)) (node (node (lf 3288670247) (lf 1022418281220735008) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297806) (lf 7674728336952530599984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577781943) (lf 125353386279012))) (node (node (node (lf 10403029131) (lf 95665028497454) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 8117243009348296425484) (lf 1482805) (lf 1482805)) (lf 121510733373595) (lf 3178809)) (node (node (lf 1237015) (lf 112158508449868) (lf 1237015) (lf 1237015)) (node (lf 466993) (lf 855780696156143636) (lf 466993) (lf 466993)) (lf 108203214782563297027211302) (lf 3449251)) (node (node (lf 157232310435854) (lf 1022413881966198798) (lf 157232310435854) (lf 157232310435854)) (node (lf 5302231115) (lf 8117306070738196004896) (lf 5302231115) (lf 5302231115)) (lf 8523735119) (lf 963872583899070522)) (node (node (lf 12416589993) (lf 1022435873675477028) (lf 12416589993) (lf 12416589993)) (node (lf 14027448521) (lf 127558248546408) (lf 14027448521) (lf 14027448521)) (lf 2056411) (lf 837768490630152236))))) (node (node (node (node (node (lf 155655) (lf 98964368425004) (lf 155655) (lf 155655)) (node (lf 3020251171) (lf 124807321796646) (lf 3020251171) (lf 3020251171)) (node (lf 1728595) (lf 999917877686108228) (lf 1728595) (lf 1728595)) (lf 1720444884832141422)) (node (node (lf 1155085) (lf 95665968349230) (lf 1155085) (lf 1155085)) (node (lf 3557072917) (lf 7674566187574735667212) (lf 3557072917) (lf 3557072917)) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 5838921751) (lf 981897975981359182) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 999907978860085268) (lf 1597507) (lf 1597507)) (lf 9076870068535266394278) (lf 3416479)) (node (node (lf 1319065) (lf 1022438071222370318) (lf 1319065) (lf 1319065)) (node (lf 13893214411) (lf 8117360113933724549152) (lf 13893214411) (lf 13893214411)) (lf 16040714415) (lf 102263642095674))) (node (node (node (lf 1335443) (lf 963872580610506796) (lf 1335443) (lf 1335443)) (node (lf 11142049619144025096206) (lf 1044959919931719728) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 51132995510293) (lf 3227913)) (node (node (lf 927837190414786694) (lf 1026919679409291316) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437512780695877238806) (lf 855766402102116366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967070927) (lf 3424597)) (node (node (lf 5972959257) (lf 981902374027870294) (lf 5972959257) (lf 5972959257)) (node (lf 918844288368394372) (lf 999887088273063958) (lf 918844288368394372) (lf 918844288368394372)) (lf 15638241449) (lf 98965106622508)) (node (node (lf 125906229436579) (lf 1044959918052671508) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114897932) (lf 8117504229121800667168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023635) (lf 117656804573268))) (node (node (node (lf 581639) (lf 113258019799084) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 124809469526084) (lf 62125695688749) (lf 62125695688749)) (lf 135804653068487) (lf 3277077)) (node (node (lf 14026940559) (lf 100064014860342) (lf 14026940559) (lf 14026940559)) (node (lf 12416622761) (lf 7674566188674247294990) (lf 12416622761) (lf 12416622761)) (lf 1777873) (lf 3195229)) (node (node (lf 14698111123) (lf 125352782299236) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173379) (lf 122058542596118) (lf 127007486173379) (lf 127007486173379)) (lf 1958091) (lf 9060614188)) (node (node (lf 127005338443943) (lf 1022408385213284378) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920481182758551566) (lf 8117450189224807006246) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16443547829) (lf 1026940570868416602))) (node (node (node (lf 1384593) (lf 126451354222636) (lf 1384593) (lf 1384593)) (node (lf 3691405331) (lf 127558584352872) (lf 3691405331) (lf 3691405331)) (lf 14564384921) (lf 3326247)) (node (node (lf 14161207443) (lf 927853681746493516) (lf 14161207443) (lf 14161207443)) (node (lf 8389091381) (lf 999906878945787918) (lf 8389091381) (lf 8389091381)) (lf 107598382910851810972958756) (lf 3539307)) (node (node (lf 14832279693) (lf 1022435872064864268) (lf 14832279693) (lf 14832279693)) (node (lf 7047159881) (lf 855780696558796826) (lf 7047159881) (lf 7047159881)) (lf 8389500973) (lf 1026919680147488820)) (node (node (lf 7046766629) (lf 1022431475360464928) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434513) (lf 8117540266714912718896) (lf 62127843434513) (lf 62127843434513)) (lf 2007273) (lf 8322416647)))) (node (node (node (node (lf 286739) (lf 927841584031383596) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 1022435873809694758) (lf 3959808043) (lf 3959808043)) (node (lf 6107586627) (lf 8560226107782356140102) (lf 6107586627) (lf 6107586627)) (lf 1720444884832141422)) (node (node (lf 9887797121270128132100) (lf 837768495059386420) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 855780695619272716) (lf 134702591025301) (lf 134702591025301)) (lf 1810525) (lf 3457347)) (node (node (lf 963853893275631750) (lf 113258020077646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624713411) (lf 7305604289999667413014) (lf 13624713411) (lf 13624713411)) (lf 62129454243941) (lf 3539325)) (node (node (lf 3422871587) (lf 1022399588717477908) (lf 3422871587) (lf 3422871587)) (node (lf 13893198019) (lf 7969822190140798730272) (lf 13893198019) (lf 13893198019)) (lf 13577312605488510795824) (lf 112158508154885))) (node (node (node (lf 106501) (lf 102262098051116) (lf 106501) (lf 106501)) (node (lf 11142328842320922066958) (lf 124808529952848) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 48934106488855) (lf 3178765)) (node (node (lf 2214731791) (lf 837769594571014198) (lf 2214731791) (lf 2214731791)) (node (lf 101717107859607) (lf 8117243010447808053262) (lf 101717107859607) (lf 101717107859607)) (lf 1827037) (lf 3473751)) (node (node (lf 12416393367) (lf 117656066588758) (lf 12416393367) (lf 12416393367)) (node (lf 1026932878649892996) (lf 7231916392896497319958) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 893003) (lf 102263641554988)) (node (node (lf 8412526037914533249156) (lf 1022408384944848918) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 8560280130087163756576) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 9060614228))) (node (node (node (lf 1630343) (lf 126450682986540) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 1022438074980466758) (lf 7583703081) (lf 7583703081)) (lf 8191327264458147414166) (lf 3211543)) (node (node (lf 14027071633) (lf 918836586887086138) (lf 14027071633) (lf 14027071633)) (node (lf 11585104749883086422042) (lf 7674638246268285353998) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 999920078052524192) (lf 3375461)) (node (node (lf 120409073868947) (lf 1022395190134030348) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466154191170060422) (lf 999906879482658838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056363) (lf 9060712492)) (node (node (lf 127005875364007) (lf 1022425977399590938) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967751) (lf 8117396151526836600880) (lf 131405666967751) (lf 131405666967751)) (lf 7986798679) (lf 119855089664007))) (node (node (node (lf 1646761) (lf 8456732716) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 7674485122781442850828) (lf 12550840499) (lf 12550840499)) (lf 12765696388745191374922) (lf 3440943)) (node (node (lf 1220629) (lf 8043744298613848326220) (lf 1220629) (lf 1220629)) (node (lf 1024045) (lf 5903633724897170210836) (lf 1024045) (lf 1024045)) (lf 9003074085041039229092) (lf 3441009)) (node (node (lf 120957017686156) (lf 1022398488803180558) (lf 120957017686156) (lf 120957017686156)) (node (lf 15638012103) (lf 122058542628890) (lf 15638012103) (lf 15638012103)) (lf 7584211047) (lf 98964368424967)) (node (node (lf 11342766245) (lf 1044959918857977888) (lf 11342766245) (lf 11342766245)) (node (lf 12396576851988690042896) (lf 8560280138883256778800) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1777849) (lf 9060728956)))) (node (node (node (node (lf 1204357) (lf 1026920777309929516) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 1022424879364341808) (lf 3020251149) (lf 3020251149)) (node (lf 14698569923) (lf 999917878491414608) (lf 14698569923) (lf 14698569923)) (lf 3326211)) (node (node (lf 918813498284261508) (lf 927840487606960180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098977826827436180) (lf 936853185493598220) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 68725718556749) (lf 3342663)) (node (node (lf 1677910037) (lf 117656066375764) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 6493974572352735019030) (lf 14161633475) (lf 14161633475)) (lf 62129454227529) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 1022413882368851988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 891817190561988640) (lf 14698504331) (lf 14698504331)) (lf 974931) (lf 963883579015348302))) (node (node (node (lf 1155205) (lf 963882476215304236) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 14899724387) (lf 105015240155279) (lf 105015240155279)) (lf 122610110882003) (lf 3293453)) (node (node (lf 3288473613) (lf 927841587118587958) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 7305604285601620901902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967054497) (lf 3227993)) (node (node (lf 12416458905) (lf 1026940570130219098) (lf 12416458905) (lf 12416458905)) (node (lf 56630687948871) (lf 999895884366217238) (lf 56630687948871) (lf 56630687948871)) (lf 811083) (lf 117656804573228)) (node (node (lf 30239724216359) (lf 1022425977131155478) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707800064226900869260) (lf 936853187104210980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566565) (lf 981902375571374166))) (node (node (node (lf 598057) (lf 117656066375724) (lf 598057) (lf 598057)) (node (lf 11879694504) (lf 1022435876628267088) (lf 11879694504) (lf 11879694504)) (lf 9076798001593970114710) (lf 3522847)) (node (node (lf 1812111379) (lf 102262098264122) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 855785093800067086) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876195) (lf 3359079)) (node (node (lf 10805797005) (lf 1022405085738827788) (lf 10805797005) (lf 10805797005)) (node (lf 5436416071) (lf 999917874599100438) (lf 5436416071) (lf 5436416071)) (lf 7584194661) (lf 927837189810274350)) (node (node (lf 8486322024707362447494) (lf 1022407286104293408) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8781650092566125297862) (lf 972881984928546864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023639) (lf 1035953265466703879))) (node (node (node (lf 1812045835) (lf 918829989012013102) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 6789077436038792790028) (lf 12282388643) (lf 12282388643)) (lf 12765696388194831515674) (lf 3408183)) (node (node (lf 12147925139) (lf 981896877275037772) (lf 12147925139) (lf 12147925139)) (node (lf 12819316918) (lf 7674566191972782178324) (lf 12819316918) (lf 12819316918)) (lf 57731273252903) (lf 3424627)) (node (node (lf 1812127759) (lf 1022407284896333838) (lf 1812127759) (lf 1812127759)) (node (lf 15638077641) (lf 999913476820959258) (lf 15638077641) (lf 15638077641)) (lf 8523735143) (lf 100063880069125)) (node (node (lf 11879653541) (lf 1022424878559035428) (lf 11879653541) (lf 11879653541)) (node (lf 12396716465226405969936) (lf 1044949475510779984) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1040507) (lf 1026916379263352876)))) (node (node (node (node (lf 1597575) (lf 100064014286892) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 990888681689284656) (lf 3020201997) (lf 3020201997)) (lf 64327672078421) (lf 3547567)) (node (node (lf 81605370723237347941498886) (lf 98964368687156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424633159703) (lf 999920072951300108) (lf 65424633159703) (lf 65424633159703)) (lf 1810651) (lf 3178833)) (node (node (lf 2214797333) (lf 125352647884884) (lf 2214797333) (lf 2214797333)) (node (lf 112713432342723) (lf 7305631311597431685142) (lf 112713432342723) (lf 112713432342723)) (lf 15638257893) (lf 9060057093)) (node (node (lf 88255274378863047984037892) (lf 1022431474555158548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 122058542678048) (lf 44535388872717) (lf 44535388872717)) (lf 2007267) (lf 113258758275150))) (node (node (node (lf 1105927) (lf 112158508154924) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 1022425980218163268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 135804250415303) (lf 3244303)) (node (node (lf 5436219409) (lf 981884782647132214) (lf 5436219409) (lf 5436219409)) (node (lf 3825655833) (lf 6493974567954688507918) (lf 3825655833) (lf 3825655833)) (lf 1810649) (lf 3391835)) (node (node (lf 6107127827) (lf 119855224160346) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821735768226848774) (lf 882809990636142614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941731) (lf 126450682658821)) (node (node (lf 88858040197222780681601030) (lf 124809469149206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 8117360117232259432486) (lf 1695823) (lf 1695823)) (lf 7852564533) (lf 117656066375685))) (node (node (node (lf 1384583) (lf 119855223881772) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 1022438076188426328) (lf 1466419) (lf 1466419)) (lf 1549287205854838808) (lf 3309861)) (node (node (lf 12013707411) (lf 1026922977944174650) (lf 12013707411) (lf 12013707411)) (node (lf 483381) (lf 972881982646845454) (lf 483381) (lf 483381)) (lf 1876069) (lf 3309929)) (node (node (lf 14832328845) (lf 124807321583628) (lf 14832328845) (lf 14832328845)) (node (lf 5973286981) (lf 7305631313796454940698) (lf 5973286981) (lf 5973286981)) (lf 8389501029) (lf 95665833492485)) (node (node (lf 3825541159) (lf 124807321747488) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125265038) (lf 7969876242132420296752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577650871) (lf 126452159528965))) (node (node (node (lf 10403045515) (lf 95665833803822) (lf 10403045515) (lf 10403045515)) (node (lf 3825639475) (lf 999881590043754508) (lf 3825639475) (lf 3825639475)) (lf 122610245066955) (lf 3227961)) (node (node (lf 3691192343) (lf 112158642765900) (lf 3691192343) (lf 3691192343)) (node (lf 466977) (lf 7231916391796985692180) (lf 466977) (lf 466977)) (lf 131407277777095) (lf 3187075)) (node (node (lf 157231907782670) (lf 1022424877082640398) (lf 157231907782670) (lf 157231907782670)) (node (lf 6107537483) (lf 855775199403229216) (lf 6107537483) (lf 6107537483)) (lf 8523735087) (lf 102263641997370)) (node (node (lf 15637815465) (lf 1022438072698765348) (lf 15637815465) (lf 15637815465)) (node (lf 14027448465) (lf 999907982081310788) (lf 14027448465) (lf 14027448465)) (lf 2056379) (lf 918833285130780716))))) (node (node (node (node (node (lf 155659) (lf 98964502642732) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1022424878693253158) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 8560262135479863541828) (lf 5839167571) (lf 5839167571)) (lf 1720444884832141422)) (node (node (lf 9887652990688889487364) (lf 819754096549871668) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 8117288045344570212364) (lf 101716973740181) (lf 101716973740181)) (lf 9224371956933029609626) (lf 3375425)) (node (node (lf 84023517546404981246148614) (lf 981897976786665550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 999913476418306068) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 3441021)) (node (node (lf 1319057) (lf 124809469083662) (lf 1319057) (lf 1319057)) (node (lf 13758980291) (lf 999895885037305888) (lf 13758980291) (lf 13758980291)) (lf 62129722695761) (lf 112159246417996))) (node (node (node (lf 1597587) (lf 981886979388424236) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013457958) (lf 1022424879901212728) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 102762974726248130400632852) (lf 3260681)) (node (node (lf 927837190347636870) (lf 1035926878664048692) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107957911) (lf 7231799294908138962958) (lf 101717107957911) (lf 101717107957911)) (lf 14967038159) (lf 3473749)) (node (node (lf 5973155865) (lf 981902374833176662) (lf 5973155865) (lf 5973155865)) (node (lf 8412634141899923931268) (lf 6789149499130388987926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1049465172316979368) (lf 100064618266668)) (node (node (lf 125906229469349) (lf 1022401787874983958) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 999913477223612448) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 119855827861588))) (node (node (node (lf 1171591) (lf 113258154016812) (lf 1171591) (lf 1171591)) (node (lf 62125695688745) (lf 1044959921273897028) (lf 62125695688745) (lf 62125695688745)) (lf 122609976533143) (lf 3293461)) (node (node (lf 11879456909) (lf 918836584202731578) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 8117288046444081840142) (lf 12416622745) (lf 12416622745)) (lf 14564335777) (lf 3342685)) (node (node (lf 12550627467) (lf 126452159610982) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 1044939577221775382) (lf 127008023109831) (lf 127008023109831)) (lf 1958059) (lf 8321859589)) (node (node (lf 100617059360931) (lf 1022413882771505178) (lf 100617059360931) (lf 100617059360931)) (node (lf 12322920480632667160590) (lf 855785096081768496) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523800679) (lf 1035947770123173978))) (node (node (node (lf 1646737) (lf 126452159529004) (lf 1646737) (lf 1646737)) (node (lf 3959840803) (lf 5903597691702104670220) (lf 3959840803) (lf 3959840803)) (lf 1777865) (lf 3375405)) (node (node (lf 12013756563) (lf 963882476215369804) (lf 12013756563) (lf 12013756563)) (node (lf 8389091373) (lf 999907978457432078) (lf 8389091373) (lf 8389091373)) (lf 107598678076771388835266596) (lf 3285391)) (node (node (lf 87971266199692) (lf 1022438071088152588) (lf 87971266199692) (lf 87971266199692)) (node (lf 13490512069) (lf 7674638252865355120666) (lf 13490512069) (lf 13490512069)) (lf 7315497005) (lf 98965107114036)) (node (node (lf 3825606697) (lf 1022435873407041568) (lf 3825606697) (lf 3825606697)) (node (lf 62127843418185) (lf 999917876343930928) (lf 62127843418185) (lf 62127843418185)) (lf 2007225) (lf 9060712560)))) (node (node (node (node (lf 548883) (lf 100061195714604) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 1044959919260631078) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 999917877820325958) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 9887797121270329483268) (lf 918833285667848244) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1098979476296319140) (lf 7231916387398939181068) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 51133398294605) (lf 3260741)) (node (node (lf 7896026202252887867526) (lf 113258154393678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 7674539171474529533974) (lf 14161584323) (lf 14161584323)) (lf 57731273498665) (lf 3359103)) (node (node (lf 11208532131) (lf 1022401787740766228) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 8117396142730743578656) (lf 14698537163) (lf 14698537163)) (lf 974965) (lf 112158508154887))) (node (node (node (lf 172037) (lf 102262903357484) (lf 172037) (lf 172037)) (node (lf 105015240155307) (lf 138002669486160) (lf 105015240155307) (lf 105015240155307)) (lf 12618104419557713788998) (lf 3195149)) (node (node (lf 3288473615) (lf 918834385179476022) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669463) (lf 999881590177972238) (lf 135802102669463) (lf 135802102669463)) (lf 14967087265) (lf 3539287)) (node (node (lf 14563877015) (lf 117656200904790) (lf 14563877015) (lf 14563877015)) (node (lf 1630279) (lf 7674638250666331865110) (lf 1630279) (lf 1630279)) (lf 892971) (lf 113258757996588)) (node (node (lf 1026919682161262724) (lf 1022413882503069718) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793800333) (lf 855780697229885476) (lf 121509793800333) (lf 121509793800333)) (lf 1859763) (lf 8322187269))) (node (node (node (lf 204817) (lf 8322187308) (lf 204817) (lf 204817)) (node (lf 7583703057) (lf 124809469542470) (lf 7583703057) (lf 7583703057)) (lf 9076798002144061571222) (lf 3293463)) (node (node (lf 14027202705) (lf 8043708259921224646714) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276699) (lf 7969786151448175050766) (lf 105015911276699) (lf 105015911276699)) (lf 827491) (lf 3391845)) (node (node (lf 120409073868939) (lf 1022398488668962828) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466157489704943750) (lf 999907978994302998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1663147) (lf 9060728876)) (node (node (lf 6715398561535624495238) (lf 1022431474957811738) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 999900284157624368) (lf 114912858267791) (lf 114912858267791)) (lf 7986798647) (lf 119855828140122))) (node (node (node (lf 7379454317793767374980) (lf 810743598760230958) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 8117206980551277395980) (lf 12148170915) (lf 12148170915)) (lf 12765696388745191374874) (lf 3457327)) (node (node (lf 10182836929063844724740) (lf 8486466156383682871372) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911309487) (lf 855766402504769556) (lf 105015911309487) (lf 105015911309487)) (lf 9003056068993060733092) (lf 3457393)) (node (node (lf 2214813719) (lf 1022399588314824718) (lf 2214813719) (lf 2214813719)) (node (lf 14027399365) (lf 7674728324857902694426) (lf 14027399365) (lf 14027399365)) (lf 8523751535) (lf 98965107212340)) (node (node (lf 11879653543) (lf 1022408385884373028) (lf 11879653543) (lf 11879653543)) (node (lf 101553901283135817486237712) (lf 936856487383924804) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 15638143161) (lf 819750793317302316)))) (node (node (node (node (lf 1138823) (lf 1035927976698888236) (lf 1138823) (lf 1138823)) (node (lf 3288703013) (lf 1022425978875985968) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 8560262142076933308496) (lf 14698569875) (lf 14698569875)) (lf 3416479)) (node (node (lf 1171471) (lf 981883680853753908) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 122058542514188) (lf 1499191) (lf 1499191)) (lf 1567320846287716428) (lf 3457357)) (node (node (lf 2214797335) (lf 119854284357716) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 6789122477532624715798) (lf 1613893) (lf 1613893)) (lf 62129454227497) (lf 3473791)) (node (node (lf 1351717) (lf 124807321649172) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 936853186835775520) (lf 1679437) (lf 1679437)) (lf 974899) (lf 981897977524863054))) (node (node (node (lf 1220741) (lf 981896874993221676) (lf 1220741) (lf 1220741)) (node (lf 131404458762415) (lf 15235530942) (lf 131404458762415) (lf 131404458762415)) (lf 119311441748167) (lf 3326221)) (node (node (lf 5435957261) (lf 1035927976699134006) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 7674539167076483022862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827025) (lf 3277145)) (node (node (lf 14564139161) (lf 1035947768579670106) (lf 14564139161) (lf 14564139161)) (node (lf 98530627489893313900199942) (lf 855785094336938006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 614443) (lf 119852807585797)) (node (node (lf 56628003282983) (lf 1022431474689376278) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898132620) (lf 8117450188125295378468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566549) (lf 1026938371845161046))) (node (node (node (lf 79791760605869320014184452) (lf 1026940568519524396) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879694480) (lf 1022438075651555408) (lf 11879694480) (lf 11879694480)) (lf 1777753) (lf 3178789)) (node (node (lf 1812127763) (lf 102262903570490) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998013082) (lf 8117396132835138928654) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1892579) (lf 3424615)) (node (node (lf 14832378011) (lf 1022407284762116108) (lf 14832378011) (lf 14832378011)) (node (lf 5973286983) (lf 999920073622388758) (lf 5973286983) (lf 5973286983)) (lf 8389533805) (lf 95666572001326)) (node (node (lf 1384489) (lf 1022408385615937568) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 990896383438061616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023607) (lf 125352647884805))) (node (node (node (lf 1812062219) (lf 918829989817319470) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 7231799293808627335180) (lf 12550824099) (lf 12550824099)) (lf 122610379350227) (lf 3424567)) (node (node (lf 12147957909) (lf 1026932873548824652) (lf 12147957909) (lf 12147957909)) (node (lf 12819316910) (lf 7969714097152671875092) (lf 12819316910) (lf 12819316910)) (lf 108203214782563847118798918) (lf 3506547)) (node (node (lf 157232310468630) (lf 1022408384407977998) (lf 157232310468630) (lf 157232310468630)) (node (lf 8560262142083443769540) (lf 6493992592248802672672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449927759) (lf 100064618840118)) (node (node (lf 12416524453) (lf 1022425978070679588) (lf 12416524453) (lf 12416524453)) (node (lf 14027448525) (lf 122060287754328) (lf 14027448525) (lf 14027448525)) (lf 1007707) (lf 95665833492524)))) (node (node (node (node (lf 1204363) (lf 918836583665713196) (lf 1204363) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 1022438073504071728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 51133264076821) (lf 3383707)) (node (node (lf 113811198713999) (lf 963869284625989684) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437512781245968695334) (lf 855765302590472206) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 14832853197) (lf 3211601)) (node (node (lf 3825410069) (lf 126452159529044) (lf 3825410069) (lf 3825410069)) (node (lf 125907571876035) (lf 7674566193072293806102) (lf 125907571876035) (lf 125907571876035)) (lf 15638257865) (lf 9060712453)) (node (node (lf 88255274414891845003001860) (lf 1022435872601735188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140365) (lf 1044939577892864032) (lf 51132727140365) (lf 51132727140365)) (lf 2007251) (lf 113258019799045))) (node (node (node (lf 122887) (lf 112158642372652) (lf 122887) (lf 122887)) (node (lf 8781505959233624260750) (lf 1022431477776384068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441649815) (lf 3178773)) (node (node (lf 9731956877) (lf 1026920778920919094) (lf 9731956877) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 855771899660337166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1810641) (lf 3473755)) (node (node (lf 6107127819) (lf 1035953266137808996) (lf 6107127819) (lf 6107127819)) (node (lf 113812943986883) (lf 936853186164686870) (lf 113812943986883) (lf 113812943986883)) (lf 1941707) (lf 126452897726508)) (node (node (lf 88859811084653856798556166) (lf 1044959918186889238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139599) (lf 8560081975002093977638) (lf 44535523139599) (lf 44535523139599)) (lf 7852433461) (lf 117656804884566))) (node (node (node (lf 1646727) (lf 1035953265466703916) (lf 1646727) (lf 1646727)) (node (lf 3691421747) (lf 124809469689944) (lf 3691421747) (lf 3691421747)) (lf 1549287205720621080) (lf 3162407)) (node (node (lf 14161191059) (lf 1035930177198932026) (lf 14161191059) (lf 14161191059)) (node (lf 483373) (lf 990896381156360206) (lf 483373) (lf 483373)) (lf 57731139018789) (lf 3359083)) (node (node (lf 10805747853) (lf 1022424876948422668) (lf 10805747853) (lf 10805747853)) (node (lf 7047028805) (lf 7674566195271317061658) (lf 7047028805) (lf 7047028805)) (lf 7315693645) (lf 95666572329006)) (node (node (lf 7046766631) (lf 138001461280800) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 8117450194722365145136) (lf 1712209) (lf 1712209)) (lf 2023657) (lf 126452897906790))) (node (node (node (lf 11476787339) (lf 981880384600621102) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 6493974566855176880140) (lf 3557187605) (lf 3557187605)) (lf 122610245066907) (lf 3391803)) (node (node (lf 5838675991) (lf 1035941170838667342) (lf 5838675991) (lf 5838675991)) (node (lf 401441) (lf 7969786154746709934100) (lf 401441) (lf 401441)) (lf 128108608413863) (lf 3219847)) (node (node (lf 1318945) (lf 1022425976594284558) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 8117315077937450762272) (lf 6107553867) (lf 6107553867)) (lf 7449731119) (lf 102262903357445)) (node (node (lf 15637881001) (lf 124809469263908) (lf 15637881001) (lf 15637881001)) (node (lf 14027432137) (lf 7969930296323065118788) (lf 14027432137) (lf 14027432137)) (lf 8389566557) (lf 927840484519739436))))))
set_option maxRecDepth 524288 in
private def p19430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136c0ca40a7808e029a284c4d70a110436024810c821f012408741138092044a088c0490221029602380a48143011c05040a3808e028a04ac035012903e601b80f88217012408544ed89aa13b2277c4d509dd141e26b85068a0b135c282450389ae140a0d4c039035106b601c81ac835f00e40d7432780760c9a192c03b06490cae01d832a865300ec194432d80760cb2169c5fd05a50b562fe82d485af17f416b42d98bfa0b62278c4d509e12c162f98b04994b17ec65246df80961b7a307c60f0021338605e835507e50206050807f0102154266fc05701de19043114ccd999a092412587f6999b220c1218868984b0d3426c83130b652d862a58213042216cc208c411082600aa5adc1210066333234dc16d02d201ec04a460d8bea15ec1e2860d184a1a6a583c047009608f2582c5f70bea24f23e2c04d0899119e23387c495432c1c55083c116092c6e024804b056d2b065608b1b02ea2d6a563cb61164605d456344f989a215e42e781bb09f119b633682268cd31bc43344cdd806e00e466dc5c3186d3366205846e8d331bc434c4ccd8842333221bc4370b650a7e12f82bb053d33261b08cc88cd71c443354cd783b2283a664ccc900ad335602b8cc9011d1b4e37886d289ef15d427b46258df2189402b43f387e632f665e80569983015c660819a99a71b4437d870699a308c40e8464b8dfa192a3e2c46900dd04d609a87c48de71c14379859a999f0f0421687948c4f189c02b4ccd999a03c4359c6b30c831bfc3204ccd86ba117a665c057010e33263178622998f171c2e788c48cef1bec33b4cc58b7a1bd637d86f50b351ad637c86b48c731bf431c4cc385ea08ea317c6ff0c5d1f16065806e8e5b0bb4170872c8f871f143e1806e99830cdc31146278c4e03c43738644997f117c62bc05718ae1ada65ec6250df21a8232dc6f90cb532ee09b806e997304640938430996f30ac2db852d0c0532d62078313069132ce15b82b101c204b40864cb184f209dc1c342a58ba20a92355c6fb0d551a0e34586828db31bc436c4caf848608a2656c53f0a760f54262844c995717e40a08470995331ec2a84c6b89a231aa653c0c3014532962a485ad09110a9608282a499470cd427b4ca18a1a162a64fc385076132761b9806e991305c41144c238bfa308416c8c2304ee09e46444c9b98ae015a610c5fd0a9e08441098c208cfb1be433e4c87881610c230fc56f0c3d1b8e371853898fb17cc2e4860898e317f42d8827704f2321c2454703883e2fda30bc6170e051c3e1f0858c8d7717dc1be856318e1187e2fb870f0c3e31f21c8c3910d55187e35d86050c3e163c380860299331c4435d4c7d8bee11c4237853118f9182e2fa860a992f0d1c21d4c958af6182a387c5f30e1e1c4c30f86170e021af4238846f0a5a1644301445381c2044a12bc56f1875095612b806504a9113622985a508990e4637d8714871b0e441c6802a992717d430186710c0f17d42e385750c0d13ee26884fa9923135c2c083470bb21422647c1f303da13b236fc4d709b60742360c61f0dbe14e230dc61b0d8132362b18493186b17d464686030e02187c35d870f186932361bf857b0bea163c2c88605187211b2645c7050d7932261ca8c87872600aa1c3c38b070e00aa642c605187330e435e408381060c54074802a9907156c387861f0dd23206125858a98ff143427c46d78dae1c5263ec5950c0931ee26c84db005531e62e486048d2f1bc434b4c7798521ba263ac105086531ce204848f08d931c638986170d7a1c3c30f87010926180c2c8846c98df15bc3024c5d84961632338cc5d0e1d187630e86708c3317d430c466d8cda1b5e37d86d698db080c12282268dc31b8429c4c6b866a13ea30cc2030c3131a63068c5b044d19be29c86bf0de21b8a30cc60d0e2e18643378243044d319e097810a98cb101c21746058bea1812631c0a7014a01f406080c318c32e045b2cb2b02de2d9262fc6bb18bb1c44380422d8de219ba106c5f5041a08b43068c5b8cde1bc438b4c5981b203e262bc6e70c4d3156185834a98a700e40f6818f0359314615582c8989f103c24240dd81be03742d94c4d84da0b4a60ec10b0bba0432159c26b056510ee2ed8c1c879b0da41e68402886b10d421d85b2989700dc098806e888b13fc1b684449893063c0d54c478b860a42622cb9506b22e7a621c36706d20ec25bbc3850aa111160258444801307a40f28b76800300240008217033511160e980290699110622284410b653106026836d00dd30fe2e18294987b054c14a465982be0a5219bc6ff0cb107560f6804b031e074a005c231009607bc0ea40038016000c0008057066e1884349c6fd0d250ffe1ff806e987717d42e5860c9873185c3894c1f983e122a0ccc4cf0b7a15840cc4c3784da0a52275c4d509d530d62fa857b06fe18142ca846c8d1318743444c3382820b32618c10502ed30be190802a895317ec20784a9071e120a33fc7050cfd06660cc84e68b3317d435d86bd0c3e185c38087130c0614a430245678bea182438986170d7a0df42b38c2f0b3211b2617c5f50afa080c3038c2d8a721c4c370c7050dc130ae2fb8409092211b2614c7110e1d309e2e58608984b186c38c4c23891216c416c4c218912307e20a84170055307626b8583039a1422188c311069d306e031806904b5) (ReplayFast.packedGroup 6 0x2c645c48af308ca34146d48b9706aa0d6c1b18b9517262e7c388834509fe13cc5be8299065213742748b790506062c0cf81c10caf18a432b46478cba191a6d4cd050bd231146d3c3cb173918ce579805300a20e5c1d68a8300e603c431980889a0b119468284c5172d34161a8835506b62e546828b929b4b0c2c1924da380e602726d0c079017e028a6cfc5af0b460ad26cec291052a366e0fb81aa9b33175c1584c9d807632721f9c36101760fca446c88d05be20126cbc2e905ba20ba6cac0790129364e04f82f69b23103c2274d8f8816101c48c4d7785c235da6c6c2ed1049362e66984e09b1302bc0568b8287e302ec0588abc8387076c0e143eb87d601441f84d8786c2296a506ca4b141a13d45304d85883e03c26c1c411089d360603c80a08e230d9c3884d7f8316066a6bec9a5050a28026bdc2351af3030c1294d7785be21523fdc2ed05c20bac3fd4d758ba204140bd8d73878210ca6b6c2731ad935c60ba8abe9adf083c62646338c6619126b6c2ef041e0b6a6b5c313083135a608285d1054133be13982ef19dd359e2e4860885430aec12f82a09acb080c6964d638586354a294c7190e16182c30485290b1e180a6b0c2730b65355e361861b0d061c646ab46fb8afa1bea6afc2b90521357610082d89ab716042ec83470a05356629b82cc9aaf182c30485330b2e0b326aac57d0c15354e1358c469aa309ac161828e9a9f02cc0474d4d881211ba699c26d1a2a34ca2b2c5630ac9352e1368b611899352619784508c3b0dfc2bf83c68a73187429c46718c0619c43044d4796c20b626a2c3f7070a34362c08d0c9a8717142754c8f8b82323a6a0c53508d934fe03c802a9a7b174c28445cf8aea173c38a8c3a9a7715ec61d4d39820a0cd42194d378252042a69ac26d05b120ee0dd82268acb159441d45cf89a2173c37a4d3384da0b5258dc57f163534c610982d69a5f142c2824d2d813615fc1144d2b84c20a92694c1050ba2321a693c37f013615fc1e24ca9825e04420a7c1790caa1b0a0a6c14f029a0b446544d2584da0a42691c12b0215334666881e09a4315a41944d1f8a5a180a68ec14b1845346e2c285509a330e2424f84889a2f09b42d94d1585b2083c17c4cbd997a0fba689c61b0e32182266cccd91185344638986170c05343e2ae85b50c0510c62048430995b0e246564c8f8ba6323a686c34707a9342e18783248b3316fc37a44318b6e124437b859908da1c4c6854391872210c2685c5310c09341e298860a991f147428185070a76160c6478d07039d342630187011852182a354c6a90e15341e0c784ec9a0b0c2c1a44d0383e6073a164c13105913406645846c99ff170c1644cfd868630ca67dc08107b133e62b4832309d533de37987128b37186c2cd4cf580fa0282679c0e1025a042a678c6230cbe06f2677c20f05a5307e03e80a68abf157c60f4ced8e26322c0f046f79916185c37b4ceb8c961852674c07d194d339e03e80a299c30fdc1c283d499b30bb440c4cd58ac6180a651c38f1945334662f8602996f03140524cb386fa11b2656c49b0905328e24e848298e707f42934c6d881231a61bf846c98a303840854c33889a112c209810a984f128c2078482983f0c642704b1b84061b1a1ebc54507ad1c46185834c8e0b03fc081860f0c2907861be81e08dff011467046fd805a335237dc5f518d1020602380808df32c6c65946f78be632da378c5fb183d1bbe2e68ca28dcf129c65646198afa1862106c57d04191b962fc8c3289ef134427b46e38096334209ac1fb02691b762fa8cd88db704b462846d58ae631b2368c5f5184d07862fb8c728003078400046cf818e096a270c4cf09c103be01780ee833b00c40ce419f8062067a0cdc03103350c6e019831a811700b4045408d805a0232043c02d010d02260168088811f00b404741078082041a04ec03f013906fe02181be8383010c0e041bd808606f2079c02f01e5070e02181c281e300bc0784339808a0ce219dc04506750cf6022833c8c1317d430446cb8e0a1b3a364c7110da9194638886508d1f1b9c34746338dce18ca345c6e70db5184e37c86128c871be432146798d1619e232ac68b0ca91aa636586a88ca71b2c32946c78de21b8a184c6f106111b1637886ee8d4b1bec35246b98df61b42342c6850d8d1a4634286908d471a1435c46958d0a1a8a346c6850d2919ce36486dc8cc71b24339465f8d92198a32ec6c90cb9184637f86108c571bfc362460f8dfa183a314c6fd0cbd166e37b859a8a731b9429c43098d1a0c2202bc62b00ad188e31480568c43188c02b46158c42015a008c6150021184e30980108c2318440084ce58e36181263fc56d09a231fa35ec7130e0a1af423a4c958bea3252166c5f90599180e2f9860288e317dc23844758bee11d2236c5f708d911be2fb846e88e717dc23944e3899e138a272c4cf09c9139e26784e698cf01246334ca7808e329a65ac04d196930760248c1c991f13546474c59806e316262ac04d18a9114e024845299c715ec63c4c4f8bf6313a626c5fd189931260f68c48888b07cc22241cf8096073a0e8c04b03a1074e02581d2869b01341a6434f809a0d3a1a5c04d06950d2602683488623013418841ab807206aa243c5fb090d12162fd848485b717f416d448b8bf6122a241c5fb090512262fd8488832b)) (q (ReplayFast.packedGroup 6 0x2ac6d14e3183ea06aa6c4c0b11b110fc605e83f08acb155c2b244f78b8e13da371c1ef0dc538be0fd86ce9c4b02fc7124db786ce36da688c3711b7931561b38c54989300e46244c2d89a230b430342719a2230ea137c27104dd32c61c38cb102860b62078c12101e138b607a82949c57176c2844cbb83f632ea714c1f504b5073e32b82d9041e073a702c3251c0a0ca2713c42d01ae041a712c0791b4216140504e238b0a33d2710c041023618926a1c1a91a8606aa70fc0c507a2339a70ec53f07b5386e230844c9c3316141ec4d8581aa04846c242d398920b4c2e28cf89c2f030c67a44558baa1152137c26f0055385601481aa8d1f0d6c20d839b06371a3c18d4d178bfa345a709c147028631ea708c2490b15383e1b4834a9c1b15cc1144ae995d210b45734d219a420eda1d9c3b3076e15a46db4e0b8e12305636984e6957f155455f47038e062c0a607cae9182a0f0460742a7822a0a9a60ecc1d088616ca488c12d0556042a339c4df12210cf605180a1077a088419e45198ce61462073c0e901cd38261cf8e0780e602ac0444e058ad213b2701cc9b0d6e1172700c397011137fe1de80a28d1f1a3c22d4dfd86e60ca26fdc0b7073a02226fcc075011137de0e3810c9beb0dac1a44df381b2043221cc045087110d62e1826d0869005600a801900dd004e009801700dd0a3607c8287051a16ca6f8c5810a0918ce08e863281170dcc04542d383da0b4a313c02f0c4d03ce187832a811b02340798d7e8cbf035414180ee8383010c1ac84f50c46197c0e04def81aa048420f80f181e21acc22d4443888603940864c6781c2319a6f6c1ff03ee13b26f5c3d319cd284617e82ff142137a603e8c7a9b730b0c6dc4de7815a26026ebc58913c9335e4c8812113cd28066eb8a4706b6296a4f7c9ef19ae28026f2c2851afd378e092811d133d378615681d29bbf02fc6c0408780ea021a6eec0bd015e26026edc285113127be0f281df13dd3766019803113e9375e1b1835f147d33060c58cc09bab02cc05d89629ba70ebc1954dd1805e00cc4cc4dcf851636e26e6c043007e25da507cdcd144a076c5074dcd83d2077c5014dcb933610b44c64dc981aa2d6a6e3c589143d37161aa86209b73135426d8db89b87137c4f049b5808a01044da43cb8b4616b426b84d908a2113c1e5834a9b83109444c41ad89aa136c0fc81ac9b7f0f446d04dbd89aa136419446738ce6188a1d4c3a906de0c9a6ddc299135136e60fb81ac937b293c52f842d137905160a48145005536de18583288d1f1a3c35b4db5871e0f6a6d9c1f103a531660948c5885a7063c0d4427784ee08441694d038a12340c2814db189e207e42754daf8bc6179c2d9449f8296127c6114dad8712126c2434c718b6231c2378c54f0422084c3784dab881611d26d4c4750c361c6467146ef89a21bba23bc5b108ee11fc61082da98bf180c62f8c689b4f04b40884c7189160e546384da5868e17642254d618bae17f46b04c4f8946313a6ccc50d0ada3202656c4a31959365613982d29903156c6404d4b8da61afa682c51d0be1327619a8ce30e2e1a641e14c4584d616ca5cac3f7193d1b2e36586ea96fb09c407a829096ef15a41d883b909d60324292852300dd2afe28684e08d2316942f8466598ee1812331c5fd1a95043e08781c781ca038c2d9412b804a0084060812b0142071c08546358c6a18521ddc3bb0a7e0eca32bc27704220b62327c0bb0d420fb41de8da0867b13d40df833d0d1a1992323c329064a15a45bb46358c5206f411080a089ff0a2c07c43dd8b8a13c21ebc3d707b90946311866304a113f618d86910c6d119629d8545076d10e61ac862487f301b412c43ab84d636621d3c5db0b0607342824055817e3652029c35100aa2e7c622836306be2e5c5c9830b064a014c1fb834881cf039c2d942a781a603c2029c053173210e45ce4193832606b20cec5c109d904de15782a70b6503ce32e863480ab014c2f48b9880a70d841ab8b97172a014c0628abf00aa369c0ce405586c22e5c02980c91506031455f80cf170201941ae8b9306ae2e541858365173e0d444ee89df072e0e9c1d583f9069613cc27e84ff0aa22df402a813703162de4045c4e90651015610c8b7909d206440d5405381e62c641ae8b9306ae2e54185804d06c22e5c1b28b9f00a60d444ee89df193a07cc0fc81ff03fa2df45bc8b891702062c14c8da5072e0eb41d383ab1506086402a8abf079e0d2c27e84650aa101560288055044601cc04581bc833b0d945cf835d17260d5c5ca830b06a20c9c2748b7909ba0d845cb80550696100c27984ff0192033c5be8a831702062c111819c8c670354078419d843206fc32b819c826f014402a822300e606fc045c08b0c5e1982079c357172a0d441b08b9706ba2e4c1858b9d0796111c1a44053826e2e641ae8b9306ae2e541858361172e0d945cf805300a201541a8832506520e5c1fb83ad09ba13a41a4834b15062de421584f309fe2df40c580f315e604a40988b1917120a640e086610cbe18bc3278107000e0222079c13717320d5c5ca8365173e0d441ae8b9306160d2c27f8b7d03160d845cb83a713be27741d584fd0aa20ea45cd806301da107c0798283171204b458c80d30c662afc232c07f014503ce0298055033e191c079413780aa0d4409781370266) (q (ReplayFast.packedGroup 6 0xd263788c7105b10a7624284870b62153c16c42098b8a19ba086c409021905362ea844e821b0df42394101978e0bfc5c4407f80fe1fac4a287ed129616ec2aa8101091a0434455826d0b8608241078d6f05b204ec14e8237029a24f420484a102b623f461b831906fa065c2398d4b09cd053624d847b0ad6053214ec26d041e0b64256886d049625142dd84a10286051c47e834906322f82104c10d1156170c080848d10da252c03f89450aaa16ec26787ed0fd622142b982031c661284582893d11fa102418c837d0d8e1b0435386cd0852139c0768197186d0436174886c820301fc4a285bb10da252c3f687eb05d222ac13685c302020954677820f1ade231416c8231027638cc0a18147160a24f410a8349021a23f410481590776033c12d82c503ea0a3a104cc3703ea37cc713825a821b10242dd84cf0632123c14e4101928a21b417488ab0b8609b412585bb0fda1fac719893d021a33bc1078d6f118a0b640a1814718f6082410a834909f22ccc5ef8101020a24bc2308be516b62c040ac83bb096e2faa27cc5c3128a13e4212841b0a7217ac2f68be915fe137c1458bb08a730a44147815918920eec2628b3117760a645e544f9965a0414497846117ba107c57e8159077612dc5f043498fda1fac63d820f19de170c136886d128a17f418b8db7069230dc14785e3051a0c3c0158195036207244a48cc70d9236621a4c9450aaa21b40cb8c4909ce1ae43768d991292174c2c18508842b244408580f7052108264a288fd04120852086c94510da0ba445585c304da092c2aa85bb110a15cc10183490bae358c16180f501ee0a3c0cb8c49056a043423085f10a16138c3658c80869322142b987ed0fd638cc49e8b050b8609b44a28555099e231427c894909ae174c68b857f0692050c0a382f90a7209dc626890f005615041878b948693195c16c8d470a82151c2a78d031b6e310c1898b95069115fe4a288fd01e608522a2c53b0a8a0ec2186c30d06550a761be8b4b178a11cc14e829b0b350c161b88328842b0c642478bde841309b419580f3065a00a468b806d0356178c14742058ae6162a03fc7e90fd61fb44a5886d0b82156c125807f04aa306c677820f1c662c1449e840905d222ac1368d6f05b208dc11a82310276050c0a3810b0a0a2524268856d0d361b0c47e857f091e0df425684bd02ba056c2398c3705221afc0d381a50bc61b14363825b0056360c640858d041208140548305042a24bc1b185130e0a29f2361c26d05b2051c0a185c109aa17f42b4866f0aa217ac65881a5051d15fe09d840910da1fac47e848f06fa15fc63f469b987a061c0d3825a8aff080410a815914f629bc0b98a868a0b1474143c5d30a0908060b680c70d3501fe436824b0b821fb43f58e33160a24f4204807f091a12b425e84a111fa0df4100813b0286051c0ad84730d7e39344428cef118a0ba4455826d186e0a446b781a50bc624446c1892f020a2cd2100c37d0496393c67788851c9a1afc0f0407f8fda1fac436824b1c6624f4582855b0b821354100813b02860a1c1398d6119de22142b982030d8623f450e890f00fe15fc04d8978943b15a45ca83f7070a0c841db841902aa118425384cc8d871024247837d143a31fa143c147028617043f687eb05d222ac136828711fa19bc2f58291051e03dc0d284e9070e2dda337c56909d630bc27642d1834a00aa143c26d118a04ec20485c10bfa123c1be8bd708e60be416886c30d120a1c5c2830302a6357a143c5c10fda1fac26a82fd179a178c48885b3166604140b9892f15a2104411c81a5032908063f687eb10da092c719893d160a156c2e084d51c9e09cc2eb8d6119de0b646a38885040215042a3854f042615cc33788fd050e12ec2658187144202842bf83db121d0a1e32b893d0b8221b426a85fd02d20a1c06e8db106421062337c48f06fa078450e866e9c9f0ba468a826d11550a1e32b87ed0fd605a40b58287091e23f404880f501ee0e1c015832116ed0a1e5c282fd05d22f3445585eb050e0a2c16c8541033939362ad8573040628843634d159a2a0b52725c0571c931a541f64afb97ae2bec20f8bd48a330d8c28c4133826603e263fc66f08e51b2663f86c90dd133ee2a3854b0a9e33ea723c1fd04b5391620484729c87033c12d4315862a106211dc23b194e08fa720c1a909d938fe1dd83b700760e1a71ec023083138ee2fb84090de530be0d28c2e9b6313c46d881a89a031b6427d4c1f98f2102c680871289f315e412484f880ff307c053807f05b115fe2bf8243040614e271cc5330c0938de24e8e349c2315cc7084e35890605142428487082e0e540154483882a0e4c24143ff88020ffa336c0f502d114e61bf85391a5913e60dd866d09f132861248ca09c67127468e4cad881e32b2714c27305b1389e0c3816c89f3143427c470580821c125bbc5c116ed351e2fe8d46829b17f40a64c2d8bea30b2138c55704e10c6e1ae831a811b076404641c183be0702146c13105190fce09283f28b9f17d42e74b618bfa2d82612c04d1849318e0238c629c23155c70844358bfa10d264ec57b1939379608d8e2685a700e4169465f823e197a37bc1d91bc9134e24886f68613134c1844df3818e38a265bc3d1196d04a60948df29aff07646bf44ff826213fa1d5c2c307551bbe2bb86ee9b47) (ReplayFast.packedGroup 6 0x2762737c4d509b638c26ebc9ed1bae2762736c54909aa14f426c836f1cd70edc1954de981c237a2734c43f07a9198e2e18c710cc5399e06586569ccb155c61a4e3985da214270ec53b1c39304e60c8aeb0782304a22ac04d0092103c22a4d378ba614742834caf840632ba436c5cb053d1e6e3ce879b005514ce0a58403893a21b21e6c38108e90f261b483cd08060f242a8422b81b234da112c22b0a660892340c5c90d0134c60508cf51a610b3620586810cfe0b343898e389cc70da41a64c6b8b9a31aa455c5c30bf615241ca88aa9b17072c7154415882a105c29f8d8a8b3310242cc4c85899e32126a2c1f9035532666148c990816351463c4c6b8aee31aa730c37f08e1397e03d802a92f317ec4bc4c378b862df407a8d9b186d362e1ca838905a1076602181d88ac3133c2b04cd38aba362c6694e5d8aba317a497c92f05ed2c6e1c4849b0761157e58d855e99a712446874b1b99a620ea467c2e1119d15862b08b1a9cb704ec6994c838ade320a72cc583110530ae2488c2b0c3614a272bc7171aa939562e486fa8d5b1ab421943a587d20e9405a858c9ca715bc6b24e518b9210c2727c2031c1b09147064c5f8812124462f4e4d827611d2722c5cb0861122e1c7848a8e0f12443834add808a010c56e4ca3894a328a71ec13b09f1237e15c82b49057237c176882a9c4f0dac1a6432784920c9a6f9c5d50be136c6065825a9b2301f40a84d8384960c9a6b9c25f0b7e1bca6b2c60b1ac3134c3894cc18ade182a0ecc1d919813546088810b0baa071a65dc3710076011c0618cba9a37083c68d470b8c361c2a644c0d30c4d1b1e1be86c6928b17ec4a24add8b8e322241dc5b710751fe625187f88abf16ec2af4635808618d219ec1df0679018e0358063080512165cc817315b9089e2538226864f1564242430b86160c9a33fc67f191635426afc559107935661f283c29aa3356423a42078bf2081c2ad86c69a97041442a4683820a249a340c6830e361a0430d840b0c0a351629884749a83153c11e4d2f817a1882381c70317f1347e145816c9a33129c6a2461d848a35921c3c09107160eda190c569070e00ac19083b08b8b026c30e42d18b8a0b42681c203048a087a510c26d14412f9e089845317cd34062ab860299db071c08946ad9a021ab2138c56f04e11b7636e8c39987231e266ac56f18f1334662482b48a07176c2814cc78af61812644c57509f51c1e64586171a3e1c1a642c5550d8d31fe0b4816d00f6054241dc49519a90f760628cf485a30f7416842438406090c41d4c71807200dc14a45d9868e17642c08d02985b15d46164c6d99da182223dc47b17011c2e3858cd498bb090c6b24c43990a0782617c409184305046ab846e983709b40a58d14982b322c6a04beb8ab631725cdc3731b790fe603383f895bf2b7c5a1817317352fa609d8168858309ac07b82c1052108161248204865b0dc419644f1849215cc2c643dd807600e427842d185a20f725f3c4171a312f861c483b697bb04c407c4bcb8296083c69a4ba5829605aa5b9c5dd16c1190e32186a090d7088417c422787ee133203fc07f044e0bb44354b698baa170c1368b611a69140e2c08502915709bc2d945f38b6e17cc20388aa90f3142c3a7485d871e121a113c07f05c2089a423c58917f51fe623085d51b211d3e2eb85c3058617c2384c2b90be11c1e2488e44844f089c383807e853b04142e88d7302f9089e14e84ad00fe089c0a587088d23167c348470985da2f744238cdd0e9e3082113c70900fe155c2db885d0922089c3fc48479a6a2f72384c29d096e12ec256807f0aae16dc24a86030e121c0411686990d8a32640f08ba510ba12940a58d6d16e609542428b8516d2211c43c8573040632225d2c85d02962f2a5b9c24b108e15c41f0837b078a2e940b88b72979734cc5ee429d80fe1c1c14e807f17962f7617582ed100d2f2e66e82ed10ba1d3c7194bc785f231325e2c36307d92cb61ae8e02853b01fc14e870785da20c214ec707053a01fc2db85570ff3180c3808c9905d60bb43fc8807041e09b416c813b1a991c362e985028e0f01fc14e8bc5044f16dc2ab86030e1208b438386a50e0232643868689049215cc3628e110b1a35342d38363081210a46368c2b0a6e08a411380b103be0fb43508625165a049c08f8426978b16dc2ab8cd08b4f010c01f822a8b4316842d385f0853b01fc246849110ba0bb414e883090bb0bb442e4bbb809601342844b77827611ba596c2490ae62bf41814aff83761b5257ec17108da14dc1144acb831e0ad20e8c18f03a129be24e814b189d0a760a5829c885300bc0198428944317146a348e3828213e2455c4d1115521b61c784a5090d01fe03f886d11c528762e18d5090db0b7c4364979881e16ca4a4c5db0a0d25162c2838f0aa124be2ed81cd0569243e2c283d48fd715cc11686c50daa1fac64048ab8b9a1bd2442c22d0d8a089c2c587eb836234ba387c0db01f10436247810c8de30c5c60a46c99b4205aa1d9c3bb06ce0eca361ce3d02a113b60a880db02d90f761ee84ed06e60c92360c3f7070a0eda013c02702a11afe16f885a8d4f0bfc5cd469b85fe2f32337c0c70129195e0fd82528b370384488457f82de2cda29ccbeb17ce106c5f044f988120dfc23a44858ae21c3a23dcacb02e62caa239c20f05ad)))) (q (q (ReplayFast.packedGroup 6 0x197c07789cb01a200340cd8e850073136c26c80351cbd00160ab86450092027c513811f09aa136c00289f5007237a44e580d501de09ec0d7400582ae19140308a15014628fc06580ed0092027c513811f005e0a0c32f80ef139600140068de90c4200d419b895f0432066a030c049013e289c08f8e6f13ea0a0c32f80ef139603446f480611c2e0ac408540cb813e289c05480bd016202dc05d8a1512fa257c4f080cb00f2281c11980a082af028c0638156837f07bc11986de82af028c51f80ed013e289c08f802f0b46167464d8045147a055c1b5836d0be1055e01780a3147e03b404f8a27023e326c01f897d008a28f426b84d906960f4c52240ed86a20d841aa843f1481028e04f8a270996278474f8ea512fa132c4f080a302e2272a067c283035e27d2051c09f144e0a0405189e1013e03b42a485af0a7a136c26c859d019e257c0de89f505260874392872302ae051452183b91006200424787fc837b135426d81af013e16bc076859d0521033e051815513c1028e04f8a2709ae136c1808a2b142a1b8c50381bd0442095204fc0a3013e278417f8a14813f132c04f40cd846a33d2051ce89013f028c50a809f05fe278204fc0a3142a027c06386410c5e03344af81551396058c5218d851d51033604280cd010e023c4e58e8302ae290a066c4d509b6086433040a3813e0cdc0518a07019e257c73780cd13e9033e26d84d51c6227d406781fb0146027c32080ed0a86152c2d7859d052a0a140df807b13960354077811d022a27844d98e670db608fa0dfc5490a7a19bc1d8815d02c6272c4f080d51d41033e0fd8d7b1455033610e86f6818f28fc05880b7017625f44af8e7513c1027e04f80a39d2a0aa4515409f940e027c4d981150c9a010c01780a30152188406380c5019a3a5a063c5ef147d028e503809f136604543268043005e028c50a81bf1489028e04f89b31bb228aa04fc1c30c7604b4515886b013e285405180cf12be031c4be82350142007c08540cf813e38bc50a40c78c7628ac435809f142a031c1a8812d0386281c021802f015604442318a4102423092063c0a303f63a1a051c4d709b2019c06180cf018e25f451f895f1b460ef41e08e92813f04b40e18a07008600bc2a1854b09ae136412081db0cf608f4088810b003e291c0518067013e0304062834b13c228fc51e811d1b89028e0e1812d0a96150c120867b047a0444085801f148e281c0ed8043005e028c4f0811d0c521882051c12d0386152c2a182410cf608f4085801f014604445238a0703b6010c01785a3094e34bc5208c3302420f3c3108361147d34be25385430a92131c7344a478b4602a405e80b9014628fc4f083d1079e131c619467b948e02a405a80af12be36044be46298cf618a2523ca07005e17ac523867b1a5e09622f7c361140217bc520486b9456070c4354d2f824217b45204c258c9a18820e1c1c3055628aa330cd9b13e9111e223834e8c9b077c314c5eb148d0ade4fa8e6f1429070e14b8a0700861984326802f0b4616bc2d484d70b3a26cc15b811501a6041c2158dd9142a076c52281bf00ce02a43148c250c4225f451e82230662070a0dfc1bf1a5e3a5e4be817313c118a62d185af0b52135c2ce80670152031461286290c4106fe69789e1017205bc31089cb1c3e28fc6f581be9a5f12d425c8a41147e0d846974dd983f637646bd897c9bb305cc4f08dd18976291212cc04303be1882065c0cb0572168c2ce84c90be1032e06581bd044207f412c41bd837a048c0938ea913c106f675381bd1ba20774737804313ea37640c58cf0837b06f414b8299045626ca6e8c4d509ae0d446398a471402131474b4629947e06fe1aa8a3c837b0ae473781bd053226cc4cc89f50316167408f8dd103ba010c2d18ea71d56185431481bf1c72291c27a8a3d1d5a0dac2f84ead89ae13641a6844714893aae26a84d706a219ec6398a468cf70d4474b8359087f10fc51e41bd9332047c0ee89f503160a0c0de86290cf60afa66fc0d319bd3aa62648a409d4f0bec50a8ea512fa02c451f8ea709962782752cea514553a9e0568a2b12fa3a9611a82549d4708d46c04e758a9214f473a80549d4304740774e9f8602285274ec0ad017225ea432c56f0aea219274dce9b02de05c44b74dbb9b76276a28dc24f0a353a6e4d4817512e5391e01b84db09b201f406d802a9c7338e472341d389ae136c0f981d29b7736ec4eb42db85f20b6a505ca0b14913a6674c89e29b0f361c1b2836314a9361e6c38a608753135426c83a89417296c27a8a0a9d33275c27a89ec9c170e5c1954d0f89b613540d5455d8aba16d47058d0e9d2f0d7c1b28a409d2b135c26d8db29d270d2c51e4e91947a137c4fb4e8f89be27ec21089929d1b135426d8d9a9d17257c4b28421129d3a260fd8e429b87370c4f64dc79b8e286a73dc54b0b5e39ea743c12d002a2442742c21d12bd3a0e4af839f147d3a0610b89d89cff25544ec821913a925c64d3897102e6270221fc4d709b210fc1a64e7d86de36f273dce1305b1370e6e189d49cf3036403c8c7a994b136c26c8ca49cef04947014dc7932a108450a4a639b8e298a73ac163076138e626a84d700ce01942934923924601fc71c492380fe248a739c06704b532960a28ca49ce311842f842b18b4616bc11a82330561284650889db05f6) (ReplayFast.packedGroup 6 0x96c01d8ca51a1e135c0d7819905da21620d7c4d705da21320ccc5b5006e39742488cd314ae297452689fd143e298c092803103ca1bfa0c5c18b000a011c09a8d0f007616bc26a853d09b2167473d87fb052a0cac07a838718f5062e0e980050c0e1c5c36286d3026a011c01d8d0f1b0e16bc29e84db09b216740c581af070e00ac71681991152366440241998b7a066455f8868835f041c002418b806e181c38b86d915ba1b142ba8005026a36f403380cb09aa250c3eb886104b6320412585131436286450b8125017613d47018a03085a3a5415689ae826b01b46de411f808a032c4bf40d1806200b44ab408d82e200da043c0bb1bcd01d60178031132500de0028075006e021c2a1854909aa36f46db836f1cda368425d83d4810f130c03a403780ea00dc25d898680eb00dc00284d509b225cc6fe8e7d13da03444ea81e50062011c01d84d709b627941b180871a22279c03a89d91bae06bc05e808d0cb638844d480d918f601e473f811f03e2378208fc9d71afe09ec62c408d817a1a8426a84d91c160fd203acd110b4616742f88087008e136426d803b13ca01d405b895500f200ac06c89a91a22279c06889d5037e275c0c580c313da0d8c0fd8c4b06ce278c216833c80eb03444ea81bf13ae062c06180871a22279c03089ed13ca0d8c0f28031008e00ec26d84d900ea255403c802b01b226a408d8635053227744ed82350cad01d64eb8043138227b44f2836313aa079401884d509b201d404686210c5e3804195408d938201d44eb8d1113ce046c4d48107072e316413d821d0119021e4f689e506c6264409a8955016e021c0f1811f0242276c65d89e683c703444ea81bf13ae010c4f681e50062135426c86210c5e078c4e08e0b1bf1078e06181c3819a2772043c9e5026a255405b899113da0d8c06889d503ca00c4023803b1bae39fc3a180871bd226a408a84d509b2382c37e40878e8625544c889c1010e18c40e18624826b264409a81c38242070a09ac9e5026a02f44ec8ddf046a277209ac4d909aa0cac4f680d113aa079401889e506c604d464d86b7075e34444f4899106c6279c20f845e826b13540228134838734444f341af8b46167422b85f081a33a340f140cf83fe312a01bc00509ae00dc1de8c55019e36f41b784bb013d033e26b83bd18aa278c1e080ce806f001426a803701a204d66db89e281a3001473e800509aa13646fe813501a2025c2a185490a9616bc26a84d701960f64529899b035e041c1cb815505b208640e1890b10560b9c42142199212210417388d0838700bc1b180b1007e14342878cbd0242292c25a8a4e835f06bc08340d189aa36dc5244037800a00dc0678e7d01a204d60af8161028903465cd8e7d14b60d641978a2d133a15242a1809707b216bc26b84db0b3a03443718a0b026a28a473789f905260a0c449413589ae1e644ce803b09aa136409a837114aa0cac47f841f0942295a068c02f14b600fc04b8a191bba07a40f18d1114aa048431286310432070c31389b701a2244210cc4d509b2107c1958a57072e0ebc703896283c734440e9c5a30b3a17c20e1c115191106f626a84d718e5033e73e89e480e70ab474a4037800a0d5401b80cf13d22e6c1ef80b109aa13646de832b072e0ebc4aa8073011218b431b86390d2a02741f7822107f2375a067c037000a15241978543012e0f7c1ec84d509b2033c19581af89420512067c54b0b5e135426d859d02aa058c0af82d91342367426a84db035e070c4fe4037865e0f7c1aa80b1007e001429e848d019e00dc0a2815502be263c0838387037a36f20e1c2851112225417387fe837b00ec26a84db09b2017c036837306e200ac0d589d313a203444e18121083e079431341458a92135429e84d91cd500de4e0803701622554039839f0112392431b40378a92150c04b83df07b200ec26d84d9007200dc3d0814513d6055e2d185ad095612cc2284037807226a40ac89910a92150c04b83df07b202c426d84d9006e05140ab849109260a9c32183ec806f15242a1809707b2135c02580370f3217a474c41578f2e384c467410789aa136419540cf89aa1364705854902760cbc2a1809707be0f641aa80b10a9616bc1f6869f0c560b6406782e105da2082067c4970282234a065c4d51b6d027e52c83c1149d00e602480e1007100de4f289e7012e150c2a48049009a031c4d483d9199e278a002c00509662912002c005096e2912002ca411ba227840658a43000a266426b84d9147e13341b080bb006e272c030815912fa257c7418e070c6e1a541f683bd0782027c51e8447136500de6e889e1020e00144cc8037019d041e6e880cb13c228fc05d8a4106c2049452180051332257c74180750112027c31889b30d6a04a4076c42b08b9035647a81411199033e04f8171136625f40248e78819712b452240c78b4616b4024804d08a1028e0238d3e813f00144cc816f02e6272c4be8061808e391a006c4d709b2398a002c005013e289c0f381e3056d0016051809f144e047c00289b301a6018407780c70019018604f8a2709aa136c13d80ce801b034c0208a3f013e289c08f802f09ae136431f86450c96326c1a88a0106aa28f41a6842b020e0a5c14c81d3140d00160518a3f013e289c08f802f009203b40ab8645019600144be803f0c420cdc0de89f50506)) (q (ReplayFast.packedGroup 6 0x16b42a585af09aa136c26c859d00a238c404480cb01d603440b1865909120b64039898312da26144ba842101e30a143b1888b112e227401582e70926024441940738b5e00ec0288089019603440b1859d09b613547188659000602c406c807100e629844cf89fb14ba137c1428dc081b305d44e7407389b613547188003009e003403880731342264c6e589a5083619ca039c003062e1354210807314a627dc7488dda80e7034c03940d1800a033674d89c08197136c26a8e3100060c5c2ce80050b5e05544f3899113aa25cc14a8421014b0a14058889913ca01c46e140898076001405485ad0b5e028c075815503850146002805113b2279c4c880af017a034c4b989e500f2278c039c42d0111014601d85ad0b5e055407580a300a202944c1842d00e5029621580b1015e286450d800d085a285a039c97b12fe02946ee405180a201cc057896d01a602244c140a3806a136c26c80a281130144001842101e101ce0018317143626546e380d301e1013e2d185ad0112114201dc03b000a013c03984c7010f12c44f54073816e001426489e4809f00ec05b80050b4616b40278451089e129c03984bb13c9013e01d80b5015600140018087019a034406c804f135212e426089bd019626ea06cc00309ae279c4c18a1b0972130403881bf137a297450683a111dd034600183170a9214f425f83b8809f02d40558005009e014400184d509ae132c4b989d913c601c40df8307085a3a6419d88ef12521a4c18c86b108b50336043803b016e001400183170a9214f41da89e5136e292452a842d019a12bc52c40cd94aa000c52b80cb8742106c4734087807602ac05b84d709b200341a7898107a6296201dc951007625844b4800512aa02a425c8963016225346f5808712a50296006808986d20f2a043c0a902ea25744a6807907a6258c05280bd046a256201dc08700060c1c4a8800512aa013c18b89690076258c25784b512ce3a2c4b2839b085a0c6a043c951000a2554044842d010e25a2044c003060e00ec4b18969000a2554027800302c2259c3478087896a259201dc00512aa12e44b44005807602cc00280ad129a37544ae8235196e25a201dc0bb0076001404380a91d4628b201dc03b000a01c474481d2807702b401d84b1130d01e61e7807280eb172c13082cc807701e4002803b194d01ce26b84d91c1d00ee03c83d1000a02a401d407186ea06f201dc0a1046a28da002c0b91d3a034405d8a191b7e288a001c0051a2200145cd8002806f135426d8a0f1c6227ba001c0030076077c0e9803700e2000c01d81e503a63a541548db913e501c60398a0f135a05bc4e2817312ee01c4502407380e6283c0398e6f13dd00ee00181d703a6135426d81ab007501c606180cc807727bc74a82a91471000e00280750752361c01b84d509b2000c52a8a61017600ec6e98dbd065625940ad806700da0e5c4e88df90c6e1a541fa858904b6286a01dc0030196292c0e9818b006e001403a83a914aa02ec5308d8709aa13646f1899f005e10e431086310c820cac1cb83af00762592001c00509aa1364705800500ea0ea401b84d509b2051403a80050752361c0e980710196000c0c58037024a0ae40cc813501b2022431080570c5e1a546fc811f1336056c4e6411f875206bc6de811f02b6019c03683f50b12096c4e341af877a26744c783f5078216244b68ce9132902260c58037024a0ae406c80570d2a022209ac1350009066603a80050752361c0e980710196000c0c58037024a135426c802f0c42015c31786410d2a00ec6e98089800a0ea44b1896107ea0f042c4894d12b2030c0fd825a807700dc6a78089000e0ba40774003831600dc09282b9000a0ea401d84d509b236f4195805f075e375406c862100ae18bc34a83ed1492258c6fc89cf0112381c0018981085a37a44db40d9805e00c401680d9129d062e0c58073136905166e98dd480e3001426a8db7006e001403a83a914b602ec0928d8709aa13645298045028a25ac016862100ae18bc34a8dbd0656019c1cb80891c0e0fb40388dff131505160028075026b135426c8dd2823f26740ad89ce8197032c002410789aa135c29340d992ae373c4ad4075800a135426c8dfd000a39f403a40d1817202cc4ac408d824a045c4dc4075806e00146c381351a1e051404381af00ea260c4ba811f024a00c40f280570d2a260409a84d509b236f4033836706560e5c1fa83ed04b6066203ac037000a00ec26a853d09b6136403a81251bc6045c4dc80d9009200ac1c3832a80eb06bc01b8005026a343c0a2808703a6361c046807503ca07a44f88e731b7901d600281351a1e01d401f80370c4218bc0b980d11392269c36d82ab1a660bd2068c0d10072166c4ae8a2d1c1228ca068c037000a04d44db89bb1c12254408382ff0126096c4d74075806201d40688159138506be01b814503a6262c04689d302e626fc2cd8a38833316244bd83c1142d062e0228043141105164918005026a36f401b80cb09ae062c0cc89471ce6051426a84d712821f746c3886700aa092c1cb8a251436286450b8517024a02ec21c864e833300dc00280471b7a062c033803b194a04d46878d8709aa135c12d81990fa61f54498885f127e092c50f8a25143627c450c8491024a117c0f280bb18ad066600280471b7a019c09a80cb0316) (q (ReplayFast.packedGroup 6 0xe142c083d887270ff41fd806e86d7087426f823a85cb2c4c0b98aba84770e4c42b886105ca08ec41c42e590c60f4442982e50c0e217c68c8c9510810b96389886106d604ec1c982e510ad0f461c9885710c2218c728884a87270f44414814b06d72184431836b10ae0f44414884b0726391440a423b87a220a443186bb04750dae430884b07a220a4431873b0b6e0dac1a4848d0936128c41c88530ac61724338423b84761b4440a43d185c221821c9c8631ac208ea172c2e5109508fe1c984108477355430387f500fa217a054c4a507a101f62c1820f05de07346b680a9047601f411f41ff83f207fc088443f861e0ca221cc0411bca0d5c67543cd9bf60e7427e418f8096063c1e6442989aa17042d9432d84d60a3a079c1f5051d01c603880f3065a112a09bcdb7026d07460f681d0875b1c441ec43a38bee1b1a048c3ad01220c82103c55b087100c6018820707460bb43a043a385da1cc42db849108521aa4680406380c61332103c03105da0b8439b871d07961ca2018c2070fc6118422b87470f5e1ef421f85cd00621e7c19a84490e2a1aac63240318ada17343f480310fae156c38f803300060b7c3bf83cb0f9631e462187170f1a19a42b4838508720b9c3ae4207887e081c1d187ae806300c43658d988063155401843a38fd215d401984490e2e1c4c369822d0d8a1f8c22d87d70746142c22343a387461f2c3a382df0a661dfa1d1cc8b03c21e3423183a30ee9118e1c285690066000c3a38aff05be1d74173877e88b716ec55f44498c0e1fa2103c43f0f3e112410387bd08b61dd43d7846319c601fa231c407066a173438a86ab18e9116e22d83a38e9e1da41748746840f1f8c22d843f0f3e15dc38f84d10a1a1f5c3f485f50b8e325438b87150e261a5c64583a30f1a32b43d787cb08120dfc23184750eea04ec6b9876907de1d1c103877e88c710fc2e087e90b8e17543cf871f09a21d3c3b484f911c60c6c09d877f04ba0dd21d1c02d00660dec2ac83e10745116e28584498f3e10fc3f187e90aee325438b86c5088f32043a34391820a0e4461d44439a82386214dc6ab080e17cc14d8432806300c4019850d09c910fe21f87dc88531024214443f85da1cf210fc203043d10e601680311a0503460688e12884b034473d441181a222aa206c0d11a390c86068832087ff0344510434981a20d221fcc0d116e50fbe0688b6887a3034471b420981a20822100c0d104010f3e06883fe879b034471a43cb81a238ca1e0c0d1196109be068826e8753034424f438d81a211da1bac0d11a8d0dce068841086e303445b0408381a2020a1b6c0d108cd0dae0688c2286d303441c6434d81a23102015c0d1005501be068806e869715f436e411f8696047c5f1839d17bd047e1d0811e86972a4c548839b151d0cf61ce8a7a867731ac36b8ce2865716b42d285ab0b3e33b218dc5f70b310c2e7478002860f09b433141d980620762012c025186d0c062db8c5e85571534155408f816e023a0b0c3e102c10b9e2fe8d1a820f0dd408342e58b6e1c1a171c5c3187903be08a80ee81530bbc05442cd881a0f32160c5c305810ade2e18d248563170c68b42ad8b862df2147c5c3051d08562e182148557150467d42959b7a191a149c5711ab103be06980ee85230c3c6fe4163873a058a141c77d0ece0b8c3a2428182e22ab211ac1411aae32aa119c53b0a7e0f6210cc77d05ce1d120f7c2e70ef1078e53b839f1691070e026804902e606fe5a783c116a506f60268047174e2b241e08ba2826f0fdc67083d71c4a1192088c5c30525042e0968443026e042c0888449038d06be001895d073a28b2047c39f043a023a0ccc5d70be1058e0598df882c30dec2b883c2828b04b467f8d50807700ec57241358aaa15f46508c770c0d047e1cf8bda81e330a466040eb98523552052c25f0149034607580d101e209b417682df0f0103c606885c318e103ae068874905c2337439540d98ade162a068c0d10ed60bb439140d185d20bac3a440cd8ade3202065c56f190231dc12b40a99ada09cc64b81cd0bb61be2052c4cf198902260ba8b24810f2d646b88b1880f30cd463240738bba170c135897880e30d9c1854051846607bc6bc403b98020f045fe4035800a000c2d685af09aa136c2ce803b006a26a40b1815f02aa26ec4c680eb084a028c4b780af00a226bc4df8e311356196426f8dda80a300d405880af136e01c44d7403580760014054803502be014403989e5016225cc75189dc80e7001401d803502be01440ac89c11d36136c26a8e3100060c5c0af80711b8616bc0ac854b05b2135c0df80a300f23a6407a882b11460b944a04051807600d40ac800502be16bc2a582d902ca27a400189d9015e02f44b989e5014601e407a80510836021c4f3405180a227547408801109e0b9441140518b4616bc26a84d71b9e314c0d682b51b763a6445b403580760014001803502aa05744c889e9084a01444ec80af017a25cc4f28e1f13d50146002899100060c5c2d784d509b61674718808913aa0a540528972806b00ec00285ad0b5e03ac05180cd0b5a16bc0758051007600d405884c701b100d62d7854b05b216b42a481630912028c26a84db12da00d4718897b098e377201ac0030146058c4c28425006a16bc26d84d90b3a1964078897480a300ec01a80030a92) (ReplayFast.packedGroup 6 0x16a426a859d0c3a17ac00281f7032636e4163816d02ce12b4628809f06170bd451b409f8b5a168c2278425008e013432c809f137a1e52002c35b000a001c2d784d5187e05b4256835d0ff622343318d7d05d20c2c11d435d86b6109401e804b13de0d7230ec003062e14f426d85eb0c3a18960fb8d428c3b1874001831702ba0ec403dc07b00b210942de461d8a9616bc16c84110b7b16bc257cc3f08431fec30e888c8823150c2a584d509ae136c6dc8e311b6610420b1c35b000600cc0b1408d811a12ba1aec42114bd058e596816313cd0d6e001835b06ba2952208ccc305e616f2003cde319ad001600180050822279c4f2800712a9058e00180330c422cb43178a5513a2058c4b245bd800628c44cb8dc9139113960fc828e813f027c4c3444393de010c22144af93ce046c4d44443806a000c18b8a010066392c52c4043808601044d64421800600cc65f8421134510f62c28442879b0f34312429985322dfa114cae3095e2e7a092c36306c21392091c12502461a7c5c641218afa08a208ec11d024110de21e8436824304842de811b15d90d7e35b871d182e0d7c5ff46b786c21c7a092c1250d6d1c7e1ad8363180d0e2e1c582868e3b0d741b28c028e0f147424d438b8a3e0e2a03cc5cd00f11af62e0852319f116265098a2f0b1228ea33dc40b0cf5193e20586bc8af301fc48d434584ae1fac38b41cb8bb6140c6f88345039506ee0dd86fa848715e412145218b061c320e2c4d10c9d04b60e28521050d043e096810e875706c41d546ff8b06072428446f98b020a1a37bc7150e26305418d46e381f610ca36fc5d30b823412129c20f04a51a9e0588e4a891f174413086f4812b0254247459b8b362e722dec11d02422bda074c0e90b7906a60fb81a883fb390c74481fd0be1189e3538bd688e711cc6984027856e009c313436f86de342a36dcae116da05d45a246d787aa388c1eb46cb97ea2ed454a836b17dd1b1e2eb86a8812b0bfc04a45b98ee204143d2459b8b72166c58946c38bc6179c0968df6879b0bfc1e645b982de2d12138c5b904e11ade08d8127162d048e091811716711796205837f1b51177e2f285df0b651ac66a5881a86b30d6460546a98b863112064c0c900f51a7e08c8b208d2705cc56b468f83420a3a33dc56f187211d2339c26b058628742eb8cd08ccb10743794663909e0b7c46b464d858e1932330c5a1051d0bee08082fb1701197e2eb82b48cb70dfc35e8cc681730bb442440b381662e1405a8a86816702e40598a9286a7000c1af835314a51966023804d07ad072e0e5802a8caf134c61587131a0d193e2fa85c719ee181a326c2c500dd03c607886e88c3f155c30f422f845e08dc2a8464b97562d5c0b98aea896b0da448742e585ca2b0c58e817516b90b961728ab502e62c32172c17102de2aa2007c08905ca003a044c13b0111111e0928446823b047425a46478ae622121d2c55907490f062a783c08c8720ac28688dc8c6b18d460c8a9d073a302231fcc6f18ee036231dcbf3108e2f6231ac63515320e6c54d4635873e0e8460043d19c520be21d6c3d1075918b6332858c8a7f15542ad823a875b0e1423283ad077512e625c853e8c5708ec28688668c5308741ce8bb68b7b11fc36145ab861e1062043c129010d13f61c28e1889bf3a6c4b844b9817212e21f8c3f109f9112622485ab02e2137a2d5cab702de2aaa2a4cac10b7a05c40b78aa6892f125c0b8816f1545125e55e81751629112658f8ac502ea2d7a140c5ab08920a04563438b8a4201ba04ac2fd179d01ee03d809480470eec011838b1a4105961d88165092d0ec629e85490761189e1378c468c4b29fc17d8a808b6b2e1417d8b8e808b010402245ab88922c42241c483004d00562da85aa8027005400981508c3b1fec6cb43d986d20f622ccc5570ab6357a0c9c1a90326166205dc0bb0c39131e0b98ada808b011426340bb817202ea30ec0bb017a02d454240278046009a2f9cdc31cfe08ea2f7c00312b228941b589f08a9b15345c345bd956605cc58545b585fa0bfc5e445ab97060bec5c54571808215c21f8c0b907e113f627e83f08b3705bc5b6454d8a9a2cd227ec0bd09f9166626d85b28ae301140218b28879b0bf45454087810e0f3215fc299057d15b62e182c50be102ee2b680b301762a422b6ca7f016e2e0a29fc53f157a02ac53f40ad815a15b405b80b114cd15b654280ab158902b605980bb015a29b22a6c17315a502fe02380bf00dd0fc66c483f1159912c62588a9e8a7f02cc0568a688a7706140c3806e8a1f155c2ad874c8a0b160c5dd4121823a048227ec0af158913961aa8c1086cf01341b3806e89bf05cc58744c7807e2aa225cc0af016a299a090c121022a2c8225ac117024a2bc2258c17315dd12be0b98b46893f092c12487208937170427544978a7a15241da448f97220bec5c342898b860a242d944898912123c0f481db1781123e2448bb903be2f42244c1dd03d6079c5df43f984e60fe21c8c5c907210f365848b5902e62ac2043c08702e205bc5524089801e02240b78aae801f2d8c0448ac8800f2d6c2108007001e0f3203ac14100e911de2a4854307b1119e2c18504811305c40444463845a187222dc4070ba234e2224c0fb158e05bc0b98ab8888f0d8422f4411882229cc05d8a70882302dc0598af487a3))))) (q (q (q (ReplayFast.packedGroup 6 0x23c20fec2e111921e241e588ed03fa33bc439857d1aca239a0fec1fd1162172c3c483cb11ce10c447640e3809e1332034c11301c601a2100c2ed106907f646482e111e107762ed8df083a71c54368419987ee150425086c1172a024c6db82aa82b736d41eb85811c4d01c62eb85c302c619ca034c22b1b4e311a021c4130392010a030c2ed104d013e24e84a1160a0184034893b123223d449e84ad097e07f438b8715009e01c40ee85d5085624ec0fe871b0d121c5435287170d8a15643e687cb091a17f4677827310fe074c2788327040a0fa41f389070a160ac43a78939114213442e385130a1a16fc49a85c10852066420282b90dea0c0c13f81811c06109a038c1dd0baa10ac49e81fd0e2e1b1434b856f0f9a1f2c47a8919091a0804285815b00e224d41af83190a2e0e945d08e771809056e2ea815d1a6603d40ad814706e6069466d4201819a216a027c93d127615bc02781dd0d8a24ec2ac8cef10fe0814285874f02bb2284174885a809f24f449385c91232101c33b8b05117a1a0c6b483911142013c46d82f504c228d45a286f50252108c581404f8bfa34cc0ad815d0286114c0278a7d16a610641ce830f169907f62b7860718f2095c64a8939124e22f4158890683bb1afc46d406980c21274250848d00d2077447989170ac620ec2db8701185231f464a8c93124a241449b8d5b0a1614742af893283bb01a4030849d091a330438986171a0216dc05c406980c212742bc4061894212344918061046a01a417382bf00d30a9c01b82e111a9018649184bf095a128424681fd00c210240ee88fb0ade01a4677860b10ee1c5c3898249045a322c2378afd04aa2e1a0eec48d094212b425f892303fa01840f0861b0e321b446aa81dd19de330444141dd99823362030c5fd124223ac2b7855906fa307c10085d519821c5c38a87130d321b1433b8c8b196611c420285950276113c07a844b01f631640ee832f054201840b088b905de2404139887d056210a42b3862b040907f649184a1091a07f415f829b00d107f6246827103fa0a6e677829a84e300dc13886bb19de355443d42b18b0234346d283471b16104c1b4423585620df411a840905123084470428985120782173c4091842394c46542a7854e23a215fc37d18550ac64668c2f11d508d611a88d6854f231c0a0861e85370a6c47488750afa359214dce53051b0bb441942898c361c646604069851222cc47588fb0da2102403487131a66322c5bb428983fa10c42e58e5319b107f60fe88e91a6604ec30f4271806e1aec3688cd8845f17541b980f48403245401b891280d310242b78e53116601a444841fd91d6223c4748271115d077644d80371139074e43f8249127503160628ce68007000c21b410f8006043a0e3c0030d8506be0018288835b000c36341938006177a0c5c0030d51059e0018dae82cb000c1174163800637da0a2c0030289042e001810a82af000c1734073800601ca099c003079104b60018d50820f000c4a240f580060ac2073c0030869037600180e681a3000c14640c780063072056c003038d020600180808147000c06e409f80061102048c0030aa1023e00185b2811b0ae46f9407b8ade15d44a340698b96097c37b8c3a80c32db45f98b03173a2fdc31986b3088d01561b0845f0d660a9a027c00304da36bc15b40438cb212d2002c119000900e62c1812c806f124c35d8c6f0b1e0df42ca870b08d900d62e8829a80670e7c314401f875e0242006c11b0871001e2e686ac800b077415f4003800a132400380c7009a01240028003062e130c26584bb076226f40304007800a1324003842503a600142d7800d188e06b42de400d89aa136c0a98d4500a9001e21285eb000a12ec00f80070019007e00285af02be055420884ae801b000c26a8a6512d20dac4ff4005800a00340198003062e12f426283b1006a39bc2d7828f0266007c06d866f02d500d6001831707620802019c0050bda2842006c5ed0009001e00183170a7a136c31240058b5e0014021800703a6041c03481f9001a0a3c387400d800a12fc021800d007205b2006c043000e074c002810700ba12dc06881f31b3e0c2a003c0050b4616740fe80070086373c001831709aa05642f585ef05fe17ca003c0071d120012003c08d02da17ac00284b7000e010c00180330b4616b42d484d509ae136c2ce8039006a013c006818b06a626f403d81f7032636e413d8db3006e18847018641133e03bc4dc407b808600e4002804f001a26f42a1854b00f60fdc2de84251b422c1c3dd849f0a99023625f800480c3000c26a87890f4a0c643db4043800a010c0e9810703f201562d7828f013d010e00284bf02d6001425b80431d12152c2d782d90a86135c26d809f058603d46d980a3047a0bcc51b4043800a12fc0b44005800a074c71c8a10800b0d6c0018033062e135426b84db000a04c46e780550086036c030815b015a133407c85eb058636cc11589ef1b9a0234310862f02ae0bd4365895d13e6023c56f415782961094026847702ad010e0028dcf00aa152c2d784d709b60b640b585eb095a027c1618db3045602344f785a30b5a135c26c8035089e010c0b189bd069e0ef417a81af0885027e2a585af05b2108202ac00500060c5c0b2815900aa0b0c07a80a30456137a02acc5900aa137a002c5a30b5a) (ReplayFast.packedGroup 6 0x7be23080e2838334b42e2809b07ca082c0e08224838b060465c83028387172430c41a78a4a069c0ce40eb81d61ba205cc0b9123104261a384a703e6042422641bf86c20d9460640a3895a12fc26184bd01c500860518bdc801f003c0104071801e01c2071c00f01c506f6007822e809f003c0274193801e0f620b4c00f0715009e007802682a3003c3264113801e38fa07cc00f0a75035e0078392803f003c00f40a9801e02a2067c00f019d032e007823e8113003c20a4085801e1032041c00f064101e6007834880ef003c1f7406f801e082202fc00f079d017600783ca80b7003c1e04059801e0ea2026c00f0719012e00783748093003c1b94047801e0dc201ec00f010500ee007836c8057003c015401d801e01ba00bc00f060d004e2b7862c801f005c25b8013008e012401d800e8027013401e80170026007402587be803b0074248835d0f49007600b801d00971314089401d8f6a052c03b4013807a04ec18580170026052c02583f7003a1f3c3f382910f21007600e80788097004c0a5813b0616012c02c83190f2d01661858ce30e2e1b1402c830b0af6005c1ef852d06fe1f242c6824b0e7101661858ce30e26322c00b83df1b56327413f87c7061e1d62025c7cf0bca1e82009c01306a6012a009c05b00b2017402f801280f30a9c3c540778ef60b843df403d807a013625b8016807b00ec02480470c9612fc00b403b8996005a01ac44d0831007624984910f0d006e2488d088033118c38b40178076022418586070e2612ec25984ad0032005c00d801d006a1f9c026879b007a1f2425187bb066a0ac40a58218807b181c01e8712809b12943e4803d89a61eb201ac6070e2e1b1401a803d019a1d3201ec0cb0f9e15d42e3803d0f22310c3d8403d8a1a1f6c2e0850b09e600c430387170cd2013400e804700be09bc2b48e05032e00f43d086c109fa1d3428780850ebe127c10f403d8a1a1f6c28587b10812007402f85c104de381418b86070e26322c01e801906fe31a423a813b00ee1efc6f984ff02d101de28885130c0e1c5435587170db21a642ba85c7066a01e46358433078e0a4c1848459083a035c03b8621038a063430840cb894a128c3d087bf066a0ac40a5804b8f0a0b7c3a640358aae181c38b86c50db215d401a858b019a012c37787330e6a128c0a8404b8e5e0904026804b008e10f424f403585d6171c02d8059009a011c02e805f0a16143401a8327094a08cc065874f01f21ea421887c281f3170c023804d0466016400e804900ba017c275832504b613f417c849f08f5032e00d805d0eca17047204035806a032c251855701f2054618082ed0e71032e1768734806b1434285860705d61c5c34c833502c2032c3a786070e2e1b6463583350e2a00d407cc2ed0e6500d601a82ed0e4d032e00d805d0eca1d842e085691c810226044803b019603e43cc87df094a129c3e387b91ca21eaa07cc04d00960c3c2e985090a0e1604285879d0f421d540788e108197013402587a30fc2160469e4089819602243ef40cb809a012c18785d30a0e142c28e85eb061603e40a881930eb61d4c06587208327325438b86c51c220bb43a241518fce1f6c3bb875f0aaa172c124863e81f3012c02482b504d609cc64a87170d8a03e43c282dd0edd03e61418e1105d61d42044c2ed0e7d00ee01d80f9069e013402480891c36013402387c1191a07f42508c1309221e92044c03b069e01340238049037e022418540f9869e013402380490fda06fc1ae87bf01130dfc02680470092338c2058713191611d4044817509922ba201dc03b0f9e1fb41a787b1009a012c0238049093a06fc22a87bf19c6041438a87770d560ca422b85e900f225243ef403b81f200ec22a87a6807703e41a7804d003a011c024805f0f661e9c3d2849d182606fc2dc8151064a1e1c01d837b0736327413f87ab08761d5a0a8cdad0e66052c0f740f9869e0d6c3e88047009a016c00c801d009206fc0a884c9098611346078c130f6a106420f8105085a2a843b98a51035a03e20a8c047009a012400c8017037a003c0e1815113122b9c5708c95059e1c4c30b883b0f1612842668e1b009a012c00c801d0f6a106419a81930bc2141c3e3435d809a012470d435b808e127402483290992003c1a9c14b0e590ca602680471826007402f84cd181e106c20f803b15420ca4192815f0ad22f821a7c047009a0f5c3d08047009a0f5c193c2ed0e5d0c667288792861f174c282430b80fe1eca172c2c30cbd0ac6026804700920b92137c569093507ce2f48d5a8213356c64881f3022604241c982b080430084137864d0d1d0bce2be8c7884ff15ec04d827e810f021c0b442d18b92227a06fcb97098e2cfa038c5c31a6a0fe416085fd00e20b0c6b185fd035a037c50e85d70582170c1398d3507fe1504109816305a20ad4187870703a1079e0f381eb0b15039e2e180e71be50a461be867a81c3038469141af89d20a440d740ab815600b46648e0885cf069c19641bf837e2aba15fc5710df90aae3498b3a848b080c1228646854f12543d3411380921f12056c0ad022509fe1e286991cad09c6125883f049609c413f429b8282102433f4271849609243f9883d04e22f2c4198e53106d09fe40f82e1107909c617587fc8397140c02681ca846b0f4416b420589c6065c50e42018402)) (q (ReplayFast.packedGroup 6 0xfc4117808715be037c114847b02b20d8c0f4811d052600bc20f8b4081b717b42f181350112013c03982c51c861b3c07180cb8bf62e9406d40898bc604d40e180cb07120224186848108fa105c2078395071e03c42fd82c70586179c0968205196a0c44035808505e2055a102c4cb058a17b42f5831883bb0eec037843e8387130c04281c30bda12ec24381530e0608ba0e1c4c3026a0b0c04282f482c7363446c415790ba029c36d4137816a332a09ac05d084104be1b1836506b104ae2ed826b1aa604a449782b2824f09d456540e98582170c2b482251bda0b9a06dc16b02da03a406d406398c611ea02cc4051a91010e407881b006e1244409849510160b8402c8808806f206c40e88190086049c40683f7101604ac0318037102504ae095881d1032335440841278256206c40e88191cca338c40980631021010e40c8043024d04ae38986170255010e40d881d1032155c097881100c6204c61a880d0086205c2e3812b0e0230a4637412b903604ac40c412f9036206409787130c2e04ae0958d00825f207466a8818808709046488347094e010a095c5b7101d049e3f7812b1012049c02e881282570b8440d4127903615cc40e8d65101d04360398a6f0841041e0838a8d042e2a22083c21d04362eba080c2fb0201000e001823a81e311e4065407980f20bd42cd40eb82ce311a067c4070b760b3a066c5c7060d00960e28614800b000c06681350ab615bc16f8025000a13c43748c290cd630ec30486d5118222d42e481b1192222ea002c003019a0b7c0128221026a092c2ad83df000a18fc2e585c9118222d406788ba800b000c06682df004a088405182550406092c2b785f50a2e145407582f917ae182c38b822d190a1b5470685a7073202c461483ed0d4219f411082550496199c34382e9040e392c0c083031702049c00282af09922cc2075c003019a234c32188ad0ba616041a240cd8ab6033407884f0819b17d40838203045a15841df8e0c804b00942eb856f11a617f4139810d01d6240c2e486050e2e033417485ed08d2225410482b4821b118406681078e2e3302066c6c505d2033443c8894804b08840518255000604d4125802508c212a425381091272247c1448539026e23e2012c003026a092c2ad80eb004a142c06c82e90c7e1bb42c785c90d72081444f402583ba0092075c1b11892186450e82e905a1009641585fd05d2229c2e186730e9e04bc0b140038ab6000c16f802505da23741a08203014603ac0668d830a1624240838941185a0df40428934820f1be46ad81b1038624aa075c02500060b7c17688dd0682080c2ad856f0bea1bac3748c2918de164c02e86e106fa24d2012c2ed000604ac12b87170d8a360c2ad824b0b9618fc2858713191608b417483970ad60b7c46e88a5121209b40128881041e3454083813b126a043448e40258daa090c0d886f91281000e125855b0ade03ac09582570b961c5c31f822d0d8a142c5f583df05da23dc00186d5048606c44a080a302d2174c1228db70a89000e2b780eb0256095c38b86c517d60f7c38982df0ab6092c2e5863f0a161c643298c8b0e2a1aac17488f711ba220445285fd1ade2f2c69985c304da009449a813b123a085427c84091a9a11d4484848d06f216140ab82d7125611842ea84a700061b9c2b6834301f10b5e082843302fa0cbc04b84fc81d70b7c1a4824b0ab60b5c07580d885af0b7c285834f0406175c14b824b0ab615bc17687d70fb2237402e89350506182c48487170e321c6c11686990d8a194c34486d51c1a2fac0d881df01620d8c5e28df105ae392c34e89410606046461681b902ee04f4137434f85be0d26176834191ba33bc440433f89a215d41d141639952175c0b142f38b92004a16bc1830302070472540e18bfa038417c827305b215042a3854f01020f6a070c2d708e6151c2a783da80330064179407380e6018e3fc849d094632b42548c4f01c2319c0318c50845f198c170822e810f1b2404342fb85720bf417d432996d615fc5c441ff95aa05cc59b41f386c238820e4c2ad00dd05a62e9850680d7147c03580670b0614840b48341039200aa06dc0db01a104ae45f82ed0475033e253810919220d1c0f985d907ae113409580e280db01b403281ff003a033c2724115822a00ba129c26d01e6030c6bd82531899086623d82ff1739062e2fe818b04da0b646268219032a051c02441fb82a60b8c0fb8c4683e30b1c07b82b683db07c40f6828e81e707ec079402f808200bc66f432780be0eea192c0391c4d0c8e1da84c107710c86264809483ab174c0ea42c985160b22098c1310e1d0c661bb80f8861f125424882ed106d0c2e187841b06150c3e59e8ad902e62e4a185c4851681013602680f48613082403443078a1a18fa0a7c14f1b550c0629486570c3607f465985630b22165433842cf8bf2123a112c5690449003e014800e837f0d5c0df42b188121bda0c9c33f03250abe07082d504f2348a001c4cd00060f52153c6b508b906460c88d44811707e42748e1501150a4e2588af28507325462d8c5c84ff1754738426f87020e0c3074241894e07cc6d2423f8426051c16b422f85da208a112c4a100be2c6c5f083230126007210fc87105da1fc210cc2a90659082e276816a841309ac2e1812902c60abc623418b8bba062a0fec28d11d5) (q (ReplayFast.packedGroup 6 0xe4433b845705460ae436f4015925a248448685bb099e336408284070362001c4a385d1002a0a9433a86f30bea252a003c3350aee001a00accd904be22a42e1825d124216ec26e84cf036224b448685fd080e04142e88071002a0cbc28084450866023c35783130cf237d438482a2802b252c66c825f1152170c12e892d121a17f44908407020a15ec1c884570ba61c3404780ad0a3e10fc05180150956013423f84bb05f208e42a4841b050101c62038cd9020a17442a385831cb2252c304809b0bea1c4c38c86f30ca609740be813b05b501be66c8921125a01c4037890c80e33364165892d020a252c03a893b094a014c17a8b4480df19dc69581b10d5604142e8840708b6033c219894712860cbc69b404f88c2013c613406d91063954496406b83b602bc1118cf080b735b4470405388a60cac245403d807a0312022ccd901fa094201ec1e307420e6c53c40378012242a01ac2df10d1006e0fb82c8802f002402182df115900060008101014604bc0b540018036000408085ed0146038c50981010b86042c59582c3005e178c0048c6108f603746c88d1f002e041c358401b800212dc5ec400185fe04044ef8a831702086c00485eb0bda2e7c5cc81e90e96006c16182c50002051458c400184f602d410d802d00a6046c01a81370c462de432e8000806b014c13d828b022a2bca00dc5e70bc6086c4ef80090842201413b81a916f20a140108af2802b2d5406f8b56801701b42b640098036055c01a826d00160bb403f80a3001212ec038820f19de34d401b8015028e050c0fd856501f201ac4328c3b0e26185c30185b7060202e2004c01b04da00f402280091a65011667782c304aa011201ec2c501e60112004c01b0bfa170c0f8812d010209b40ab82eb05da00240ac86cf056e336c07585eb0bda065c08e803d05fe2c045998bed17ca03bc069836516b619245ef86a301da16aa01ec2eb16462e1457c8bad175203bc06981e906ca2d6c32281150aba1a2c28d40098bfa170c0f8812d006e00f431380b305f2016c17f8b23150e16d4020802d0bd617b468f8bad17522dec00483650236188409b83370001016e0598627170a2ccc17e8117179a05cc2f585ed1a3e2b445f68be5176608e41b281d9177900f60a3808104da17f412a825b04a6390c6b7820f00ce08dc118803d00b62e3c14c8b2280b70bf4155403d8b8617ac0b38d1f03ba342c0ca84ef007a01e2022c5b505fa1a6a01ac15705d60bb440188070cae2002005c15705d60bb4005880309222002015c1df0121002e00d802b19de002c00d8157091a064c00acd33028617f42e181f1025a09b400a82b7051e054c0ac801d00be07d404a401d899a07bc1dd85e10b5603d200ac2c500be01cc0c3815501f200ec1dd8367063a00d40b3400b803600ac6778d33028604ec10781f104da170c2ff8601091a055c2fe82ed00160adc66d82c5032e064c02f8043002a024c01d801d0d7a059c2f5807f04760224368809f0e2e1bc41bb4015832e05b423283bb02fe03e46d8831701160b4c67c823d0476025c27386cd0ca205e2005c01b005633bc6b781f10bfe1804246815705d60bb400a819305160b1415c8d3302b2054c0a181470bfa170c096820f04da017c02183bb062e016c2ea8461037a027c37f8189032a00c42f581b1047201bc0878045047601fc2e586d10e2e1c54369867709ce138415181e503360cdc05d800b097102ee07e862080ff01fc428405b8b56059a00ac01b19de34cc0ac81530286051c2fe85c303e204b4107826d091a055c176828f03260e5c06381d7034207d403681ed00b60f3425984b7024602ec00a83b3024a0afa063c39704da0a3c2fe805f08ca0eec045806f01ce06ac6248db709560eb40148571052a094c1828351079a02ec24481230df900ae00d81f104da170c24681570bfa01c40d18081005634d45e380c7028e175c1618a1d056a049c0e881ed037a12ac0e5851d035502060a1866c8057006c1098211037a15040ab802b034e064c0cc84aa8057006c1098211005606f42a38541003612340ab80810326100404981128327055c18780b909260a32040c5fd003a12ac04080d7032501c61368187030a01c46998bc7028e050c17181fb0a820844015801d0356148c18f849a80e317f40d682c31ac60ab40a9815f1a6a01c403b85410a9e16ac19141a384aa006c0d18d3305f20404679807307ba08620d1c2c3012906760c080ff02ed055e02e801a80e717b4071406181ae175423084a701c633f407c401b88420bb41708831105a155c11785b7003601cc41285c90ce2125406d806100862f9c17a8105168a00bc25d8b3705fa2c62074c5c3035e17c2030c0730bf60b0410480e90ce5006e17082ed105a08bc2db88310ade155c00d8060819f133c0674131816205e2097c13102d9043e092812f037e305a078c5e70215037e20d8b4c81b72334176881e81a300bc2f840cb8a4a068c0ce40c9870e020a062cb51067a2d2a048c03f0d4d01861708060811316c420c8e15187d01e62b58090805f17b42f385e3026a0224161804f0bf601cc08782c5058e00bc25b805f01ae17ec03c80dd018a032432580d106de021417a830b045d032603c80c902d900be06d85ed0bce178c09a80890586013c2fd8073021e09ec2f580e3094a021406582f51b42) (ReplayFast.packedGroup 6 0x322c6b48dab1cb6224203fc2e9107901361bf83c30c1a0cbc026405b83fa1024645846b1166172c1bf865b00b6035203ec00900f30b7c41e406b81f6041448a85d508c2053422884a7065e0584480405580120572029c147042608d2028c009195e01aa027c00900860ba4443403b8be20754330402f918a22f445d82911165003e2998421094a00ec0288055005e328c2d2859f01a20fdc1fe83fb0b62127420180a9071e013c2fd800f01ee04e40888453031e06940c8807900a615ac099400f87f6003c06b4055898a00ee24e8533094a100c2418149071e014402784cd000e17a40ad803b1b26030c31d403b8dae00ec19280a080a314cc2018ca302a616c40178c47084100b62cd84c909962fdc5a28bf3023601542cd86db018213245fb8b4517f2132c5f9807d085a2fc41b08b6d030a00b405b839f1bf218c431b81f30d2a075c1fa834d00a101f62cd84c917ee0d845a2811b16da37bc581815f152e02dc1cf8df9054e18c2028cbf917ee18ec5a28bf316da2fec028811b06c22f0c03e8055952e057c02a8b0280fb00b405b839f1bf218bc12c40558e06015200dc01b02d901ee453850d114901e60fc852680ef320c305405f8ad2069c02f406f85860adc19682ad02520094339406d847e09dc0368279010501b62b4838704ee0b540a1808280d70ba4437406580123332022c5550199003e032800e807f00fc0554035872e124c18040258ad2069406440078012001a00fc13b010d0056161812a800f252c003801512760094253890d192a1c4c645801f09f2248200fc007002a24ec01a88e1004a129c486837f129632543898c8b00b622a438d86890e2a19dc38b86990af6007c11087e30fca04ec6b688c30b960aec43682a102ea05bc1e283c706060d540ed80bd05d2011202dc5d501ea01dc2028e4c804b252c01a88e1003e001c23085d5002a24ec01282ef1186172c03588a904da03d403b81f1080a002c09d806100b501ae4a586d10e2a19dc2e5801f000e118400a893b0bee097c43682a1036203ec0a68405124202942df89430b9e119c4a34025803e00d4470820f1ade22a40128d95118500964a58a35002a24ec36885cb04be009200fc01f1296220c6aa871319161c5c116857d000e11840518015127624840f088fb10d20a0c657890d012e129c1c283f7044e38741db818702aa038202dc65b1219013607d817508a2101432d40258e2a0c6c4904015821a001e00f8015000e052c49d4007800e230c4a5804d091a24b42e4840b004a005409d86090e2e1c54389822d0d56322c6d5853106fa23ec1fb886900b601ac4418caf012e05cc219832f075a05646b182e9115101ae0038cef1185016e49680150276001c461894b0b92182438c865319321a1c139817701f633bc434892d0b92001c4618883199a186418181b10bae237a026c0150276001c461892d06961b74441807d00f5009600a813b125a24344a580250bca24ea012c01f029600564a58015080624ec00a892d0b92001c461802500d60134197805303621824036864e809b00944968015000e230c02d8713191636ac1be806d03620134029406d8a6e01bc666806c80b7359c496404d809a24b420585c9085e10cc07f810301f600943408015077a001c46187e30fca23ec1fb807f07d61a7403c805b1a2636aa02dc7e30fca14dc13781b3031a220c372805a80f30d842e4809107e601e40a786550a62339203fc01516ea0f4c25d844880d724ec012804d125a102c00a83bd0b921f8c3f2894700f6181c36e87170e261c6436c8c8b0ca636ac0ce837d11f60fdc035842f09ee13ec0ef836500f22dc43888b6f0836248203cc09107e605e2035c93b004a24b44a386070e26322c6d5837d07060b342e4806f110601ac30c886880df001c4618d6d003d01ae49683310c0e1c6432987e3110606dc0dc806b0e0a02640c1817880d7005447d83f7125a06741de80070fc61f940be806b012209545b34025809a24b420580150b92001c46187e30fca050409f813d11c235b44418869199a15f430486190e2e1c6c0d8822d0d1232bc0ba80990866321c197835700a6251c0db83330372183c01240538b0238aa026c92d0b921aac38a8608802b243400388c3125a0054026888300a606c40e6833b128d014e496857b0b92181400a88e10e2a1aac026888300a601ba038c26b0bae06b416184050dc60ad2037c007118624b416e88a904d62484203843301f60b92029c007118624b419783350876251a026c8e1125a172400388c304420b7404d82f711520eac10640158af624b42e486050e2e08b400388c31ada0054441401f806a2382003c0071295005662e8868800f24b42e882970c121c54003806f11c1001e49685d1009a220c30487150d5615f400a8105052e24842038433000e014c49d8c43178e23ec699854104220fdc2508c9f0d8206640a1801e80a7129402982f91689013614b804d11c201bc0e9404d925a248400a8297183634cc49d813b080e174432d890d0c1231b438a871911f61aac32983f705ad001e496890d000e0cd44a34015925a22a46b4867703a5001e486894b1a761c5435589210ba624b4082890d0ba20a5c203800708660cbc64785091286133c2dd8070800f24b44868921080e336408285d10362001c4a380151286252c69d857b0e2a)))) (q (q (ReplayFast.packedGroup 6 0x642b7801700ee142c30587170d8a2fac1ef80a30e361a2400785fd00ba007c07184ab00420ae42f385e3038e0c0c0118d3303e2020407a82c5028e0c542d58d6b08320ddc0148151004a0044013801b023e00f4277803304aa094c0b9856b02ca29aa013c159017e336c1198d42804b024c0ee40239246005c004856f00420ae4174800f00ba182c38a86ab0cee01dc285804f00aa227c2e5840b020a10cc151832f09ea06c40b488a68043006400f800f124615bc00b80090c161c5c3628beb07be038c03b850b0b4234542298123028e04ec348805d09560ef412580a306c61c6432980210b8600ec15b86f902b200c401182fd03d605e40bb80250121008e28585c300761a441b1856f0c161c6c34487190ca60c0c0c18023008200940088e4b0392145c00140258ade182c38b8699072e00bc341828900d5008e0be8b3b16722c9c53a81df007d00861748019003e003c491856f002e002430587170d8a2fac1ef80e300ee142c2d08d1508a6048c09d805d09560ef41b187190ca61c5433b876d0ed2013c02a889f0b960a44618810503060bf415181df1c95007e007805d124615bc00b80090c161c6c34487190ca601dc2858019049605fc18182e90572168468a813b028e054c0bb8027009e041444f4019801e00646778255003b12cc2f683208033248c2b780170012182c38a86ab08ae003c174805d003222844438d29113d0066007805d002e248c2b7860b0e2e1b145f583df1a66050c05184b30bc217b426480f5056e16ac0ac8635003a004200bc46104960ba4491856f00ee182c38b86c50e361a245f583df003e0d8c3898c8b0db2142c004800f021a00846f985a10032170c002807b002e21bc2c18039050e04ec67781ce8043142c051810d0012003c2fe82b90bce0c0c0bf81810306038c078802104aa014c0538063092e0be43a78016804317540868009001e17f4011801700422fa2011c9230a161754086800f041e10ac00485fd04da34d42b6809f0276051c29081bd00620624011802515ba011428980031c06188c0d2865d033e2ec2012c037127213e448f4023801e35bc136820f04621b3c68f8194803f142c6ad8009003e229c25385c301c605fc0468302803f142c49180450006129c071817f06060ae400cc5c11be5005e450889d09f2225200ac4a700c2035c6b1815303dd003e0048019004617ec491856f021a003c30587150d56005c16f8855108a108400f801510cd007e2e4833b066a06c40384017924615bc011810d0c161c4c24e801905ea15bc2fa842105be005c6bb8069109e1ac42e58261080e0e445a189b10cc9006600488d700be156c1258023124615bc086800f093a058c469860b080e0bcc38a87190d56194c00c801705ea35d414e817f003d00660048023001e234c02f855b1246092c086816305e60f8400883df0032087c2b78077093a108403a807c8047248c0378025004600d414488d6804b002446d40238012248c037802d0ade017c03b860b0e2e1b145f583df0022248c03784a111ae05fc285805f0496108417e802500ea0bd403982c50966008c000858915f605640a28b648047096c36780670046082a03ac2c308410096250817f12460ab463f8075065a01f40128005043d01d60bf82f5045607fc6c88328805b248c02f856f0c161c5c3628beb07be1c6c34487190ca608b403b801104960c0c0048421045e0ae420484a100ea234c03c80b11c9e05ec0bc821f01f604ec03e801705ea041401684a711b101d6491856f0c161c6c344805f049610842e183030572002438b86c517d60f7c38c86530e2a1aac11680770a16317410f807d002e35d403a407d855a142c19683a7004a190a03cc56f0c161c6c344824b06060ae415680090efe1e0c2ad87170d8a079c03b8beb06c60f7c38c865300222f14725869d02320af431c817702f622b409f809d065a0094002407584fe2362037c56f05be00243a58747109e216c14481410812182c6ab8475059a1c5c389871911c614b41c186c50536194c2cb826704d2184c31e86a100de093c12482ff013a05e2037c01301b22f140c1813080bf0024417405b912a0ba4422404782b20c9a015c4a103e217f4184867300be01ba008c011001223f2008c009002201e406d4011800e00444598047040217243c6856f19821c5c38a871b045a1b14355868904e201746778d8f10ee071441e807705062fac36a8caf06c600aa023c075002222cc0238cef00f9011e00888b3000e01f443b826b0b86177407a80470316014c02481a5000a20f2008c0110ade001a008cc3b0e2a016c03e8011040219dc08688f50b9601fc448825f053e06c464888f909a20c6c0fe407f8022080414b826d03e21754230800b00c1016e0088201021a23d414b8c3b0e26322c472805b00ea34cc71e81fc80eb01fc448405b8022080408688f5052e036c16e805b112100460438c3b0022239403a88f500ba01f603e80da80eb01d41bf808301b5004614b808718761c5433b8d6911221c6432986ab0e2604142e583bd001e23d420580751a5210cc06d80831a6614dc29a8383070204ec618819d0dba05f40c1800706ae172c3c7878d03fa107471d826304ca184c30780110c7a1854346809d048e06ec19c40878a6215ec472800f11ea01d406d86d101070a5c38a87130cee) (q (ReplayFast.packedGroup 4 0x12c00580e9008d000e0028009100a003c4918cef00ca095402980a3026a00742b7885b0c161c64329871319161c5c3628699045a175c67787f704e60a5c3a38013109e0a240088019000614fc02280d90b1a219c28b8109014e21140e083e509f2026c2e2818102f6003456740198bfa10a42e085690d7a012402580cb027603e427c82271089004e2b7885b0c161c6c344871319161c5c34c822d0e2a175c67787f704e617f442a85c90026006431f852f0a5614b40908dab02e2213c181827d0635004e42a85c910b6004c693852f0aa614b429f8599108a04845ca8dab08520fdc2d5817501ca2cba00cc50b0b9215bc30587150d561c6c344840b038a1c5c34c822d0bae33bc3fb8273052e1d1c2c381c1108a006431585810396191c0a18d5c80330a5c67787f70ade182c38b8699045a1d1c2e487150d561c6c344840b038a0704422836307be142c2eb82730e9617f4214869105720c0c0c180170022392c0368513055237c443340178512213a002c009124615bc00c80770a16006c3a7800505d21da2002c9230ade005c00480770a16006400d874f0496182c38b86c517d60d8c38d86890e2a1aac116855b001e0ba409a805519de1db444f886f00a217242058283000a080c37d8099038a13740ef8519067e024200dc9230496) (ReplayFast.packedGroup 3 0xdfc02683e307c2015c34280171cc213e424c401781f604ec0ba82d9078e16c46a44013810a216c648886709a20c6c427400d8086095c38a86770b960a8407d8d6910aa0aec38d86890e2e1a642b7830302fe05bc0b9805d10b600344228227002e0042006c37f0cb601641e3400192460014001804304ae1c5433b80090e8e1d2c03282550fee0be45ec84bb096612dc5c08bd517a606040c18361000220144368d69036a380a000c25500060be40328009000a003c0518bd9097612cc699884f0002056457d4003800a002400785fd124609cc00185c30582213c051805d0bae0b0c6b18a1d10b60a24008802b08c2))) (q (ReplayFast.packedGroup 2 0x52006c00112460014001804304ae1c5433b8009001e20146b48855002611840064013800a002400180431246095c009849d10b5004e246825f0b960ac4427400d8086095c38a8677100a35a442a85d50b960a8407e886d0362097c107871319161c5c34c87470e9615bc006824f049a021442d801300b6) (q (ReplayFast.packedGroup 1 0x14001804304ae1c64329871319161c5435585cb0012003c006826d1a662f2c0f8884f0276216c144840909f2004442283f705ae21542ea84610016) (ReplayFast.packedGroup 0 0x380011246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19430 : (runProg 6 (evenMask 217) (s19430,get4 s19430 0) p19430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h47 h64 h78 h86 h96 h106 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s19430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5078 u86 86) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z6394,Z1023,Z1023⟩,⟨(R u112 Z2071 112),(R Z7805 u47 47),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u30 Z3178 30)⟩,⟨⟨(R u65 Z214 65),(R Z5301 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u30 Z1300 30),Z6782,(R u30 Z1300 30),(R u30 Z1300 30)⟩,Z2339,Z3595⟩,⟨⟨(R u15 Z505 15),(R (R Z5715 u106 106) u126 126),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1623 32),Z7114,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2659,Z3873⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6078,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u53 Z1888 53),(R Z7425 u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2844 117),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5104 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z6481 u47 47),Z1129,Z1129⟩,Z2151,Z3351⟩,⟨⟨(R Z328 u79 79),(R Z5395 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1364 u31 31),(R Z6898 u47 47),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u112 (R u78 Z2389 78) 112),Z3691⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1744,Z7197,Z1744,Z1744⟩,(R u124 Z2701 124),(R Z4124 u86 86)⟩,⟨⟨Z892,Z6154,Z892,Z892⟩,⟨Z1942,(R Z7465 u47 47),Z1942,Z1942⟩,(R u121 Z2934 121),(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5142 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,Z6610,Z1182,Z1182⟩,Z2226,Z3413⟩,⟨⟨(R u68 Z365 68),(R Z5501 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1423,Z6938,Z1423,Z1423⟩,(R u112 Z2495 112),Z3739⟩,⟨⟨(R u15 Z615 15),(R Z5855 u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1794,(R Z7260 u31 31),Z1794,Z1794⟩,(R u117 Z2741 117),(R (R Z4173 u86 86) u120 120)⟩,⟨⟨Z941,Z6234,Z941,Z941⟩,⟨Z1984,Z7586,Z1984,Z1984⟩,(R u124 (R u121 Z2974 121) 124),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5181 u86 86) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),Z6682,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u124 (R u112 Z2274 112) 124),Z3500⟩,⟨⟨(R u65 Z424 65),(R (R Z5582 u120 120) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z7006 u31 31) u47 47),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2581,Z3803⟩,⟨⟨(R u78 Z691 78),Z6002,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1836 4),Z7303,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2760 53),Z4268⟩,⟨⟨(R u4 Z982 4),Z6318,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2033,(R Z7664 u47 47),Z2033,Z2033⟩,(R u128 (R u124 Z3084 124) 128),(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5088 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1033 53),Z6422,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u57 Z2089 57),(R Z7812 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R Z250 u14 14),Z5329,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1322,(R Z6797 u31 31),Z1322,Z1322⟩,Z2346,Z3619⟩,⟨⟨Z529,(R Z5741 u126 126),Z529,Z529⟩,⟨Z1680,(R Z7179 u31 31),Z1680,Z1680⟩,Z2665,Z3877⟩,⟨⟨Z811,(R Z6092 u47 47),Z811,Z811⟩,⟨(R u117 Z1905 117),(R Z7435 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878,Z4480⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5109 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1153 u31 31),Z6510,(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2161,Z3357⟩,⟨⟨Z334,(R (R Z5413 u120 120) u126 126),Z334,Z334⟩,⟨Z1372,Z6910,Z1372,Z1372⟩,Z2438,Z3713⟩,⟨⟨(R u68 Z574 68),Z5802,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1762 u106 106),Z7220,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2721 53),(R Z4133 u86 86)⟩,⟨⟨(R Z911 u86 86),Z6174,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1961,Z7479,Z1961,Z1961⟩,(R u121 Z2939 121),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5149 u86 86) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1191 32),Z6630,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2234,Z3420⟩,⟨⟨(R u68 Z373 68),Z5523,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1441 u96 96),(R Z6943 u47 47),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u128 (R u112 Z2499 112) 128),Z3756⟩,⟨⟨(R u78 Z634 78),(R (R Z5868 u126 126) u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1813,Z7266,Z1813,Z1813⟩,(R u117 Z2747 117),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨Z956,(R Z6258 u31 31),Z956,Z956⟩,⟨Z2004,Z7637,Z2004,Z2004⟩,(R u57 Z3011 57),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5188 u86 86) u120 120) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),Z6719,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u124 (R u112 Z2287 112) 124),Z3531⟩,⟨⟨(R u65 Z431 65),(R (R Z5668 u106 106) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7028 u47 47),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,Z2602,Z3826⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z6018 u47 47),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u68 Z1851 68),Z7339,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2785 117),(R Z4305 u126 126)⟩,⟨⟨(R u4 Z989 4),Z6334,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2046,Z7680,Z2046,Z2046⟩,(R u128 (R u124 Z3095 124) 128),(R (R Z4729 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5093 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z6450,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),Z7825,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319⟩,⟨⟨(R u78 Z263 78),(R Z5361 u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1337 u94 94),Z6823,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2354,Z3641⟩,⟨⟨(R Z544 u79 79),(R Z5755 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1698 65),Z7184,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2672,Z3881⟩,⟨⟨(R u65 Z843 65),Z6110,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1913 117),(R Z7441 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2917 57),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5114 u86 86) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,(R Z6582 u31 31),Z1160,Z1160⟩,(R Z2212 u47 47),Z3375⟩,⟨⟨(R u4 Z341 4),Z5445,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1389,(R Z6923 u31 31),Z1389,Z1389⟩,(R u112 Z2485 112),Z3725⟩,⟨⟨(R u68 Z586 68),Z5823,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1773,Z7233,Z1773,Z1773⟩,(R u53 Z2728 53),(R (R Z4149 u86 86) u106 106)⟩,⟨⟨Z917,(R Z6197 u31 31),Z917,Z917⟩,⟨Z1971,Z7507,Z1971,Z1971⟩,(R u121 Z2944 121),(R (R Z4584 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1205,(R Z6644 u47 47),Z1205,Z1205⟩,Z2239,Z3460⟩,⟨⟨Z387,Z5536,Z387,Z387⟩,⟨Z1487,Z6978,Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z3778⟩,⟨⟨(R Z651 u79 79),Z5962,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1818,Z7279,Z1818,Z1818⟩,(R u117 Z2752 117),Z4192⟩,⟨⟨Z966,Z6274,Z966,Z966⟩,⟨Z2012,Z7641,Z2012,Z2012⟩,(R u57 Z3015 57),(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z175,(R Z5233 u126 126),Z175,Z175⟩,⟨(R u121 Z1271 121),Z6733,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2319 u47 47),Z3543⟩,⟨⟨(R Z462 u14 14),(R Z5678 u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7048,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2611,Z3830⟩,⟨⟨(R u15 Z707 15),Z6038,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1859 68),Z7377,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2809 53),(R Z4332 u106 106)⟩,⟨⟨(R u68 Z1004 68),Z6354,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2054 u48 48),(R (R Z7779 u31 31) u47 47),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u124 Z3102 124),(R Z5059 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5098 u86 86) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z6470,Z1088,Z1088⟩,⟨(R Z2131 u106 106),(R Z7837 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3335⟩,⟨⟨(R u15 Z289 15),(R Z5376 u106 106),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1349,(R Z6860 u47 47),Z1349,Z1349⟩,(R (R Z2374 u14 14) u48 48),Z3684⟩,⟨⟨(R u4 Z554 4),(R (R Z5766 u106 106) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1729,(R Z7193 u31 31),Z1729,Z1729⟩,(R Z2690 u60 60),Z3885⟩,⟨⟨Z882,Z6138,Z882,Z882⟩,⟨Z1926,(R Z7456 u31 31),Z1926,Z1926⟩,(R u57 Z2926 57),Z4536⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5132 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,(R Z6594 u31 31),Z1172,Z1172⟩,Z2220,Z3382⟩,⟨⟨(R u4 Z351 4),(R (R Z5471 u106 106) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z6928,Z1394,Z1394⟩,(R u112 Z2489 112),Z3732⟩,⟨⟨Z595,(R Z5830 u126 126),Z595,Z595⟩,⟨Z1788,Z7243,Z1788,Z1788⟩,(R u53 Z2736 53),(R Z4160 u86 86)⟩,⟨⟨Z930,Z6214,Z930,Z930⟩,⟨Z1975,Z7567,Z1975,Z1975⟩,(R u57 Z2953 57),Z4604⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5167 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6662 u47 47),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2246,Z3489⟩,⟨⟨(R u65 Z415 65),(R Z5557 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u94 94),(R Z7001 u31 31),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3789⟩,⟨⟨(R u78 Z683 78),Z5982,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1828 4),(R Z7298 u31 31),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2756 53),Z4224⟩,⟨⟨(R u4 Z973 4),Z6302,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2026,(R (R Z7657 u31 31) u47 47),Z2026,Z2026⟩,(R u121 Z3039 121),(R Z4687 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5267 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),Z6758,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2326,Z3579⟩,⟨⟨(R Z490 u106 106),(R Z5700 u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z7078,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,Z2635,Z3854⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z6053,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1871,(R Z7402 u31 31),Z1871,Z1871⟩,(R u53 Z2819 53),(R Z4384 u106 106)⟩,⟨⟨(R u68 Z1012 68),Z6378,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2060,(R (R Z7791 u31 31) u47 47),Z2060,Z2060⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5072 u86 86) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5080 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),Z6402,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2079 u120 120),Z7806,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z5308 u120 120) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R Z6784 u31 31),Z1302,Z1302⟩,Z2342,Z3596⟩,⟨⟨(R u15 Z506 15),(R Z5723 u126 126),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z7142 u31 31) u47 47),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,Z2660,Z3874⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6082,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u53 Z1891 53),Z7428,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2845 117),(R Z4415 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5105 u86 86) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z6482 u47 47),Z1135,Z1135⟩,Z2152,Z3352⟩,⟨⟨(R Z329 u79 79),Z5403,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1366 u31 31),Z6905,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u112 Z2428 112),Z3696⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1750,Z7198,Z1750,Z1750⟩,(R u124 Z2706 124),(R Z4126 u86 86)⟩,⟨⟨Z894,(R Z6158 u47 47),Z894,Z894⟩,⟨Z1947,(R Z7471 u47 47),Z1947,Z1947⟩,(R u121 Z2936 121),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5143 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1184 32),Z6614,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2228,Z3415⟩,⟨⟨(R u68 Z366 68),(R (R Z5504 u120 120) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1424 124),Z6939,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u128 (R u112 Z2496 112) 128),Z3741⟩,⟨⟨(R u78 Z631 78),(R (R Z5858 u120 120) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1796,(R Z7261 u31 31),Z1796,Z1796⟩,(R u117 Z2742 117),(R (R Z4175 u86 86) u120 120)⟩,⟨⟨Z942,Z6238,Z942,Z942⟩,⟨(R Z1998 u47 47),(R (R Z7602 u31 31) u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u124 (R u121 Z2976 121) 124),Z4626⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5182 u86 86) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1250 57),Z6694,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u124 Z2276 124),Z3505⟩,⟨⟨(R u65 Z427 65),(R (R Z5586 u126 126) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1505 30),(R Z7007 u31 31),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2582,Z3806⟩,⟨⟨(R u78 Z693 78),Z6006,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1837 4),(R Z7304 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2761 53),(R Z4276 u106 106)⟩,⟨⟨(R u4 Z984 4),Z6322,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2036,Z7674,Z2036,Z2036⟩,(R u128 (R u124 Z3085 124) 128),(R (R Z4713 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5090 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),Z6426,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2095 57),Z7818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨Z251,(R Z5330 u106 106),Z251,Z251⟩,⟨Z1328,Z6818,Z1328,Z1328⟩,Z2347,Z3620⟩,⟨⟨(R Z540 u79 79),(R Z5745 u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1689 65),Z7180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2666,Z3878⟩,⟨⟨(R u1 Z814 1),Z6094,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z7438,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2881 u64 64),Z4484⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5110 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u31 31),(R Z6570 u31 31),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2189,Z3359⟩,⟨⟨(R u4 Z335 4),(R (R Z5417 u126 126) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1373,Z6911,Z1373,Z1373⟩,(R (R Z2453 u79 79) u127 127),Z3719⟩,⟨⟨(R u68 Z577 68),(R Z5805 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1763 u106 106),(R Z7229 u31 31),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2722 53),(R Z4134 u86 86)⟩,⟨⟨(R Z913 u86 86),Z6178,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1962,(R Z7483 u47 47),Z1962,Z1962⟩,(R u121 Z2940 121),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5151 u86 86) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1197 32),Z6634,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2236,Z3422⟩,⟨⟨(R u68 Z377 68),(R Z5528 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,(R Z6973 u31 31),Z1447,Z1447⟩,(R u128 (R u112 Z2500 112) 128),Z3763⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1814,Z7268,Z1814,Z1814⟩,(R u117 Z2748 117),(R (R Z4183 u86 86) u126 126)⟩,⟨⟨Z958,Z6262,Z958,Z958⟩,⟨Z2008,Z7638,Z2008,Z2008⟩,(R u57 Z3012 57),(R Z4641 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5189 u86 86) u120 120) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),(R Z6722 u31 31),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,Z3536⟩,⟨⟨Z436,(R (R Z5670 u106 106) u126 126),Z436,Z436⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z7031 u47 47),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,Z2607,Z3827⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z6022,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u68 Z1853 68),(R Z7344 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R (R Z2805 u86 86) u120 120) u126 126),(R Z4306 u126 126)⟩,⟨⟨(R u4 Z990 4),(R Z6338 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2051 u48 48),(R Z7682 u47 47),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u128 (R u124 Z3096 124) 128),(R (R Z4730 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5094 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R Z6460 u31 31),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),(R Z7827 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321⟩,⟨⟨(R u78 Z269 78),Z5368,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1338,Z6825,Z1338,Z1338⟩,Z2356,Z3642⟩,⟨⟨(R Z545 u79 79),(R (R Z5757 u106 106) u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1700 65),(R Z7185 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2673,Z3882⟩,⟨⟨(R u65 Z845 65),Z6114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),(R Z7453 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2920 57),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5128 u86 86) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,(R Z6586 u31 31),Z1161,Z1161⟩,(R Z2215 u47 47),Z3376⟩,⟨⟨(R u4 Z345 4),(R Z5452 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1390,Z6924,Z1390,Z1390⟩,(R u128 (R u112 Z2486 112) 128),Z3726⟩,⟨⟨(R u68 Z587 68),(R Z5824 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1779,Z7234,Z1779,Z1779⟩,(R u53 Z2729 53),(R (R Z4152 u86 86) u106 106)⟩,⟨⟨Z918,Z6202,Z918,Z918⟩,⟨Z1972,Z7508,Z1972,Z1972⟩,(R u121 Z2945 121),(R (R Z4588 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5159 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6646,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2240,Z3465⟩,⟨⟨(R u1 Z389 1),(R Z5540 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u94 94),(R Z6979 u47 47),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u57 (R u53 Z2524 53) 57),Z3780⟩,⟨⟨(R u78 Z679 78),Z5966,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1822 4),(R Z7280 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2753,Z4196⟩,⟨⟨Z967,Z6286,Z967,Z967⟩,⟨Z2021,(R Z7654 u31 31),Z2021,Z2021⟩,(R u124 (R u121 Z3027 121) 124),Z4673⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5249,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),Z6742,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2320,Z3550⟩,⟨⟨(R Z466 u14 14),(R Z5683 u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7073 u31 31),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2613,Z3835⟩,⟨⟨(R u15 Z710 15),Z6042,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1860 68),Z7384,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2810 53),Z4340⟩,⟨⟨(R u68 Z1006 68),(R Z6366 u31 31),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2055 u48 48),(R (R Z7784 u31 31) u47 47),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 (R u53 Z3110 53) 57),(R Z5061 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5100 u86 86) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1090 30),Z6474,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2147,Z3337⟩,⟨⟨(R u15 Z301 15),(R (R Z5378 u106 106) u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1355,(R Z6871 u47 47),Z1355,Z1355⟩,(R u112 Z2376 112),Z3686⟩,⟨⟨(R u4 Z555 4),(R (R Z5767 u106 106) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1734,Z7194,Z1734,Z1734⟩,(R Z2692 u60 60),Z3886⟩,⟨⟨Z885,Z6142,Z885,Z885⟩,⟨Z1935,(R Z7457 u31 31),Z1935,Z1935⟩,(R u57 Z2929 57),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5134 u86 86) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,(R Z6596 u31 31),Z1177,Z1177⟩,Z2221,Z3384⟩,⟨⟨(R u4 Z352 4),(R Z5479 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1395 32),(R Z6929 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u128 (R u112 Z2490 112) 128),Z3733⟩,⟨⟨Z599,(R (R Z5833 u120 120) u126 126),Z599,Z599⟩,⟨Z1789,Z7244,Z1789,Z1789⟩,(R u117 Z2737 117),(R Z4168 u86 86)⟩,⟨⟨Z935,Z6218,Z935,Z935⟩,⟨Z1976,Z7573,Z1976,Z1976⟩,(R u57 Z2954 57),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5170 u86 86) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z6666,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,(R Z2264 u48 48),Z3491⟩,⟨⟨(R u65 Z418 65),(R Z5564 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R Z7003 u31 31),Z1499,Z1499⟩,(R u121 (R u117 Z2551 117) 121),Z3797⟩,⟨⟨(R u78 Z685 78),Z5986,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1831 4),Z7299,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2757 53),(R Z4240 u120 120)⟩,⟨⟨(R u4 Z976 4),Z6306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2027,Z7661,Z2027,Z2027⟩,(R u121 Z3040 121),(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5273 u106 106) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,Z6760,Z1288,Z1288⟩,Z2330,Z3581⟩,⟨⟨Z493,(R (R Z5703 u120 120) u126 126),Z493,Z493⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7109 u31 31),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2639,Z3861⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z6054,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u53 Z1874 53),Z7407,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2820 53),Z4388⟩,⟨⟨(R u68 Z1013 68),Z6382,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2061 112),(R (R Z7794 u31 31) u47 47),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 (R u117 Z3148 117) 121),(R Z5074 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5086 u86 86) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1030 53),(R Z6414 u31 31),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2083,(R Z7809 u47 47),Z2083,Z2083⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z228,(R (R Z5312 u126 126) u127 127),Z228,Z228⟩,⟨(R u30 Z1305 30),Z6787,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2344,Z3613⟩,⟨⟨(R u15 Z512 15),(R Z5728 u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1659,(R Z7155 u47 47),Z1659,Z1659⟩,Z2661,Z3875⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6086,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u117 Z1900 117),Z7430,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2848 117),(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5106 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1150 u31 31),Z6486,(R Z1150 u31 31),(R Z1150 u31 31)⟩,Z2154,Z3353⟩,⟨⟨(R Z332 u79 79),(R Z5406 u126 126),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1367 u31 31),(R Z6908 u31 31),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u112 Z2429 112),Z3710⟩,⟨⟨(R u4 Z564 4),(R Z5792 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1760 u106 106),(R Z7199 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u124 Z2707 124),(R Z4128 u86 86)⟩,⟨⟨Z899,Z6162,Z899,Z899⟩,⟨Z1950,Z7475,Z1950,Z1950⟩,(R u121 Z2937 121),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5146 u86 86) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R Z6618 u47 47),Z1186,Z1186⟩,Z2232,Z3417⟩,⟨⟨(R u68 Z367 68),(R (R Z5508 u126 126) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u124 Z1435 124),Z6940,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u128 (R u112 Z2497 112) 128),Z3743⟩,⟨⟨(R u78 Z632 78),(R (R Z5862 u126 126) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1803,(R (R Z7262 u31 31) u47 47),Z1803,Z1803⟩,(R u117 Z2744 117),(R (R Z4176 u86 86) u120 120)⟩,⟨⟨Z950,Z6242,Z950,Z950⟩,⟨(R Z2001 u47 47),Z7608,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2981 121),Z4628⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5183 u86 86) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1251 57),(R Z6702 u47 47),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u124 Z2278 124),Z3506⟩,⟨⟨(R u65 Z428 65),(R Z5661 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1507 30),(R Z7013 u47 47),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2583,Z3809⟩,⟨⟨(R u78 Z696 78),Z6010,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1838 4),(R Z7334 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2762 53),Z4292⟩,⟨⟨(R u4 Z986 4),Z6326,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2040,Z7678,Z2040,Z2040⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z4715 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5091 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z6430,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2100 57),Z7821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R Z253 u14 14),(R Z5338 u126 126),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1330,(R Z6820 u31 31),Z1330,Z1330⟩,Z2348,Z3627⟩,⟨⟨(R Z541 u79 79),(R (R Z5748 u120 120) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1692 65),Z7181,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2667,Z3879⟩,⟨⟨(R u1 Z825 1),Z6102,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1909 117),Z7439,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2883 u64 64),(R Z4505 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5111 u86 86) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1155 u31 31),(R Z6578 u31 31),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2198,Z3372⟩,⟨⟨(R u4 Z339 4),(R Z5429 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1375,Z6913,Z1375,Z1375⟩,(R u128 (R u112 Z2483 112) 128),Z3721⟩,⟨⟨(R u68 Z580 68),(R (R Z5812 u120 120) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1764 u106 106),Z7230,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2724 53),(R Z4136 u86 86)⟩,⟨⟨Z914,Z6182,Z914,Z914⟩,⟨Z1963,Z7484,Z1963,Z1963⟩,(R u121 Z2942 121),(R (R Z4576 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5152 u86 86) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1200 32),Z6638,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2237,Z3424⟩,⟨⟨(R u68 Z378 68),(R Z5530 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1473 u31 31),Z6976,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u112 Z2502 112),Z3775⟩,⟨⟨Z644,Z5954,Z644,Z644⟩,⟨Z1815,(R Z7269 u47 47),Z1815,Z1815⟩,(R u117 Z2750 117),(R (R Z4184 u86 86) u126 126)⟩,⟨⟨Z961,Z6266,Z961,Z961⟩,⟨Z2009,Z7639,Z2009,Z2009⟩,(R u57 Z3013 57),(R Z4643 u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5192 u86 86) u126 126) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z6725,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2316 u47 47),Z3539⟩,⟨⟨Z440,Z5672,Z440,Z440⟩,⟨(R u32 (R u30 Z1515 30) 32),Z7038,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,Z2608,Z3828⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z6030,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u68 Z1854 68),(R (R Z7367 u31 31) u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2807 53),(R Z4307 u126 126)⟩,⟨⟨(R u68 Z999 68),Z6342,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2052 u48 48),Z7683,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u128 (R u124 Z3097 124) 128),(R (R Z4732 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5096 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1084 30),Z6462,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2126 121),(R Z7834 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3327⟩,⟨⟨(R Z277 u86 86),(R Z5371 u126 126),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1339 u94 94),(R Z6850 u31 31),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2365,Z3651⟩,⟨⟨(R u4 Z548 4),(R (R Z5759 u106 106) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1703 65),Z7190,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2678,Z3883⟩,⟨⟨Z859,Z6122,Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z7454 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2921 57),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5129 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R (R Z6589 u31 31) u47 47),Z1163,Z1163⟩,Z2216,Z3378⟩,⟨⟨(R u4 Z346 4),(R Z5462 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1391,Z6925,Z1391,Z1391⟩,(R u112 Z2487 112),Z3727⟩,⟨⟨(R u68 Z589 68),(R Z5826 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1782,(R Z7235 u47 47),Z1782,Z1782⟩,(R u53 Z2731 53),(R Z4156 u86 86)⟩,⟨⟨Z922,Z6206,Z922,Z922⟩,⟨Z1973,(R Z7533 u31 31),Z1973,Z1973⟩,(R u57 Z2951 57),Z4592⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5163 u86 86) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z6654,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,Z2241,Z3467⟩,⟨⟨(R u1 Z392 1),(R (R Z5547 u106 106) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u94 94),(R Z6983 u31 31),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 (R u117 Z2538 117) 121),Z3784⟩,⟨⟨(R u78 Z680 78),Z5970,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1825 4),(R Z7284 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2754 53),Z4212⟩,⟨⟨Z968,Z6294,Z968,Z968⟩,⟨Z2024,(R Z7655 u31 31),Z2024,Z2024⟩,(R u124 (R u121 Z3028 121) 124),Z4675⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5254 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),Z6753,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2321 u47 47),Z3574⟩,⟨⟨(R u78 Z472 78),(R Z5685 u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z7076,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2623,Z3837⟩,⟨⟨(R u15 Z716 15),Z6046,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1863 68),(R Z7385 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2817 53),(R Z4361 u126 126)⟩,⟨⟨(R u68 Z1008 68),Z6370,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2056 u48 48),(R Z7785 u31 31),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3116 53) 57),(R Z5067 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5101 u86 86) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1093 30),Z6477,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2148,Z3339⟩,⟨⟨Z304,(R (R Z5380 u106 106) u126 126),Z304,Z304⟩,⟨Z1361,(R Z6878 u47 47),Z1361,Z1361⟩,(R u112 (R u78 Z2378 78) 112),Z3689⟩,⟨⟨(R u4 Z557 4),(R (R Z5777 u106 106) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1739,Z7195,Z1739,Z1739⟩,(R u124 Z2694 124),(R Z3902 u86 86)⟩,⟨⟨Z887,Z6146,Z887,Z887⟩,⟨Z1937,(R (R Z7458 u31 31) u47 47),Z1937,Z1937⟩,(R u121 Z2932 121),(R Z4540 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5136 u86 86) u126 126),Z88,Z88⟩,⟨Z1178,Z6602,Z1178,Z1178⟩,Z2223,Z3385⟩,⟨⟨(R u4 Z353 4),(R Z5486 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1400 32),Z6934,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u128 (R u112 Z2492 112) 128),Z3735⟩,⟨⟨(R u15 Z612 15),(R (R Z5837 u126 126) u127 127),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1790,(R Z7257 u31 31),Z1790,Z1790⟩,(R u117 Z2738 117),(R Z4169 u86 86)⟩,⟨⟨Z938,(R Z6222 u47 47),Z938,Z938⟩,⟨Z1977,Z7574,Z1977,Z1977⟩,(R u57 Z2955 57),(R Z4613 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5171 u86 86) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,Z6674,Z1235,Z1235⟩,(R (R Z2267 u48 48) u60 60),Z3495⟩,⟨⟨(R u65 Z421 65),(R Z5575 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z7004 u31 31),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2560,Z3799⟩,⟨⟨(R u78 Z687 78),(R Z5994 u31 31),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1833 4),Z7300,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2758 53),(R Z4245 u126 126)⟩,⟨⟨(R u4 Z978 4),(R Z6314 u31 31),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2028,Z7662,Z2028,Z2028⟩,(R u121 Z3041 121),(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5275 u106 106) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u30 Z1289 30),(R Z6761 u47 47),(R u30 Z1289 30),(R u30 Z1289 30)⟩,Z2332,Z3583⟩,⟨⟨(R u15 Z499 15),(R (R Z5707 u126 126) u127 127),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z7110,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2645,Z3866⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z6070,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u53 Z1879 53),(R Z7414 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2821 53),(R Z4408 u120 120)⟩,⟨⟨(R u68 Z1015 68),Z6386,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2065 112),(R Z7800 u47 47),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5076 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5087 u86 86) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z6418,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2086 57),Z7810,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z249 u14 14),(R Z5325 u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1317,Z6789,Z1317,Z1317⟩,Z2345,Z3614⟩,⟨⟨Z517,(R Z5730 u126 126),Z517,Z517⟩,⟨(R u1 Z1663 1),(R Z7160 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z3876⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6090 u47 47),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u117 Z1903 117),(R Z7431 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2871,(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5107 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1151 u31 31),Z6502,(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2159,Z3355⟩,⟨⟨(R Z333 u79 79),(R Z5410 u126 126),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1370,Z6909,Z1370,Z1370⟩,(R u112 Z2432 112),Z3712⟩,⟨⟨(R u4 Z566 4),(R Z5794 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1761,Z7216,Z1761,Z1761⟩,(R Z2715 u120 120),(R Z4132 u86 86)⟩,⟨⟨Z905,Z6170,Z905,Z905⟩,⟨Z1951,(R Z7476 u47 47),Z1951,Z1951⟩,(R u121 Z2938 121),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5147 u86 86) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1189,Z6622,Z1189,Z1189⟩,Z2233,Z3418⟩,⟨⟨(R u68 Z372 68),(R Z5522 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1436 124),Z6942,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u112 Z2498 112),Z3749⟩,⟨⟨(R u78 Z633 78),(R (R Z5864 u120 120) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1808,(R Z7263 u31 31),Z1808,Z1808⟩,(R u117 Z2745 117),(R (R Z4181 u86 86) u126 126)⟩,⟨⟨Z954,Z6246,Z954,Z954⟩,⟨(R Z2003 u47 47),(R Z7634 u31 31),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3010 57),Z4632⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5185 u86 86) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),Z6716,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u124 (R u112 Z2285 112) 124),Z3527⟩,⟨⟨(R u65 Z430 65),(R Z5663 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1509 30),(R Z7019 u47 47),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2585,Z3823⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z6014,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u68 Z1848 68),Z7337,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2763 53),(R Z4300 u120 120)⟩,⟨⟨(R u4 Z987 4),Z6330,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2042,(R Z7679 u47 47),Z2042,Z2042⟩,(R u128 (R u124 Z3091 124) 128),(R (R Z4716 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5092 u86 86) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),Z6442,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2121 121),(R Z7824 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317⟩,⟨⟨(R Z254 u14 14),(R Z5353 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1336 u94 94),Z6821,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2353,Z3637⟩,⟨⟨Z543,(R (R Z5752 u126 126) u127 127),Z543,Z543⟩,⟨(R u65 Z1694 65),Z7182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2670,Z3880⟩,⟨⟨(R u65 Z840 65),Z6106,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1911 117),Z7440,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2914 57),(R Z4507 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5113 u86 86) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1157,(R Z6580 u31 31),Z1157,Z1157⟩,(R Z2210 u47 47),Z3373⟩,⟨⟨(R u4 Z340 4),(R Z5444 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1377,(R Z6914 u47 47),Z1377,Z1377⟩,(R u112 Z2484 112),Z3724⟩,⟨⟨(R u68 Z581 68),(R (R Z5816 u126 126) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1765,Z7232,Z1765,Z1765⟩,(R u53 Z2725 53),(R Z4148 u86 86)⟩,⟨⟨(R Z915 u86 86),Z6186,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1968,(R Z7503 u31 31),Z1968,Z1968⟩,(R u121 Z2943 121),(R (R Z4581 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5155 u86 86) u106 106) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1202 32),(R Z6642 u47 47),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2238,Z3428⟩,⟨⟨(R u68 Z379 68),Z5534,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1485,Z6977,Z1485,Z1485⟩,(R u57 (R u53 Z2512 53) 57),Z3776⟩,⟨⟨Z645,Z5958,Z645,Z645⟩,⟨Z1817,(R Z7275 u47 47),Z1817,Z1817⟩,(R u117 Z2751 117),(R (R Z4188 u86 86) u127 127)⟩,⟨⟨Z964,Z6270,Z964,Z964⟩,⟨Z2010,(R Z7640 u47 47),Z2010,Z2010⟩,(R u57 Z3014 57),(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5206 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z6727,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2318 u47 47),Z3540⟩,⟨⟨(R Z461 u14 14),Z5675,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1590,(R Z7044 u31 31),Z1590,Z1590⟩,Z2610,Z3829⟩,⟨⟨(R u15 Z706 15),Z6034,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1857 68),Z7371,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2808 53),(R Z4308 u126 126)⟩,⟨⟨(R u68 Z1002 68),Z6350,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2053,(R Z7770 u31 31),Z2053,Z2053⟩,(R u124 Z3098 124),(R Z5058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5097 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1087 30),Z6466,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2128 121),Z7835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3331⟩,⟨⟨Z281,(R Z5374 u106 106),Z281,Z281⟩,⟨Z1341,(R (R Z6853 u31 31) u47 47),Z1341,Z1341⟩,(R (R Z2372 u14 14) u48 48),Z3675⟩,⟨⟨(R u4 Z551 4),(R (R Z5764 u106 106) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,Z7191,Z1712,Z1712⟩,Z2679,Z3884⟩,⟨⟨Z864,(R Z6134 u31 31),Z864,Z864⟩,⟨Z1924,(R Z7455 u31 31),Z1924,Z1924⟩,(R u57 Z2922 57),Z4524⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5130 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1164,(R (R Z6590 u31 31) u47 47),Z1164,Z1164⟩,Z2217,Z3380⟩,⟨⟨(R u4 Z347 4),(R Z5468 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1393,Z6926,Z1393,Z1393⟩,(R u128 (R u112 Z2488 112) 128),Z3729⟩,⟨⟨(R u68 Z592 68),(R Z5828 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1787,(R Z7239 u31 31),Z1787,Z1787⟩,(R u53 Z2735 53),(R Z4157 u86 86)⟩,⟨⟨Z924,Z6210,Z924,Z924⟩,⟨Z1974,Z7542,Z1974,Z1974⟩,(R u57 Z2952 57),Z4600⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5166 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6658,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,Z2242,Z3488⟩,⟨⟨(R u1 Z398 1),(R (R Z5549 u106 106) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1497 u94 94),Z6988,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z3787⟩,⟨⟨(R u78 Z682 78),Z5974,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1827 4),(R Z7287 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2755 53),(R Z4216 u106 106)⟩,⟨⟨Z970,Z6298,Z970,Z970⟩,⟨Z2025,(R Z7656 u31 31),Z2025,Z2025⟩,(R u124 (R u121 Z3029 121) 124),(R Z4685 u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5256 u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),Z6756,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2322,Z3575⟩,⟨⟨(R u78 Z478 78),(R Z5696 u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z7077,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,Z2634,Z3840⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z6050,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1865,Z7399,Z1865,Z1865⟩,(R u53 Z2818 53),(R Z4364 u126 126)⟩,⟨⟨(R u68 Z1010 68),Z6374,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 Z2058 112),(R (R Z7788 u31 31) u47 47),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5071 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5103 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z6478,Z1099,Z1099⟩,Z2149,Z3341⟩,⟨⟨Z317,(R Z5388 u126 126),Z317,Z317⟩,⟨(R Z1363 u31 31),(R Z6892 u31 31),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u78 Z2383 78),Z3690⟩,⟨⟨(R u4 Z560 4),(R (R Z5781 u106 106) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1741,Z7196,Z1741,Z1741⟩,(R u124 Z2700 124),(R Z3966 u126 126)⟩,⟨⟨Z888,Z6150,Z888,Z888⟩,⟨Z1939,(R Z7459 u31 31),Z1939,Z1939⟩,(R u121 Z2933 121),(R Z4545 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5137 u86 86) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1181,Z6606,Z1181,Z1181⟩,Z2224,Z3412⟩,⟨⟨(R u68 Z361 68),(R Z5497 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1418 u60 60),(R Z6937 u31 31),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u128 (R u112 Z2494 112) 128),Z3738⟩,⟨⟨(R u15 Z614 15),(R Z5853 u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1792,(R Z7259 u31 31),Z1792,Z1792⟩,(R u117 Z2740 117),(R Z4172 u86 86)⟩,⟨⟨Z940,Z6226,Z940,Z940⟩,⟨Z1981,Z7576,Z1981,Z1981⟩,(R u57 Z2956 57),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5178 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R Z6678 u47 47),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2268 u48 48) u60 60),Z3498⟩,⟨⟨(R u65 Z422 65),(R Z5579 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7005 u31 31),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2576,Z3801⟩,⟨⟨(R u78 Z689 78),Z5998,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1834 4),Z7301,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2759 53),(R Z4248 u126 126)⟩,⟨⟨(R u4 Z980 4),(R Z6316 u31 31),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2030,Z7663,Z2030,Z2030⟩,(R u128 (R u124 Z3083 124) 128),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5290 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u30 Z1294 30),Z6781,(R u30 Z1294 30),(R u30 Z1294 30)⟩,Z2334,Z3591⟩,⟨⟨(R u15 Z500 15),(R Z5712 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z7113,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2649,Z3868⟩,⟨⟨Z758,Z6074,Z758,Z758⟩,⟨(R u53 Z1885 53),Z7419,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2822 53),(R Z4413 u126 126)⟩,⟨⟨(R u68 Z1016 68),(R Z6390 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u112 Z2067 112),Z7803,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u30 Z3177 30),(R Z5077 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19430 ok19430)
